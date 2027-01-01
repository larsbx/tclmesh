import Std.Tactic

/-!
The durable lifecycle for one immutable license scope. The verified and in-scope
premises come from the payment verifier and the authenticated language adapter.
The model does not prove cryptographic primitives or refine SQLite.
-/

namespace TclMesh.License

structure State where
  highWater : Nat := 0
  generation : Nat := 0
  deadline : Nat := 0
  limit : Nat := 0
  remaining : Nat := 0
  payments : List Nat := []
  claims : List Nat := []
  deriving DecidableEq

/-- Clock observations survive policy refusals and never lower the watermark. -/
def observe (state : State) (now : Nat) : State :=
  { state with highWater := max state.highWater now }

def claim (state : State) (now request : Nat) (scopeOK : Bool) : Option State :=
  if scopeOK = true ∧ state.highWater ≤ now ∧ now < state.deadline ∧
      request ∉ state.claims ∧ 0 < state.remaining then
    some { (observe state now) with
      remaining := state.remaining - 1, claims := request :: state.claims }
  else none

def renew (state : State) (now payment generation deadline limit : Nat)
    (verified scopeOK : Bool) : Option State :=
  if verified = true ∧ scopeOK = true ∧ state.highWater ≤ now ∧
      payment ∉ state.payments ∧ generation = state.generation + 1 ∧
      now < deadline ∧ state.deadline < deadline ∧ 0 < limit then
    some { (observe state now) with
      generation := generation
      deadline := deadline
      limit := limit
      remaining := limit
      payments := payment :: state.payments }
  else none

def release (state : State) (now generation : Nat) : Bool :=
  decide (state.highWater ≤ now ∧ now < state.deadline ∧ generation = state.generation)

theorem observe_monotone (state : State) (now : Nat) :
    state.highWater ≤ (observe state now).highWater := Nat.le_max_left _ _

theorem claim_commits {state next : State} {now request : Nat} {scopeOK : Bool}
    (h : claim state now request scopeOK = some next) :
    scopeOK = true ∧ state.highWater ≤ now ∧ now < state.deadline ∧
      request ∉ state.claims ∧ request ∈ next.claims ∧
      next.remaining + 1 = state.remaining ∧ next.limit = state.limit ∧
      next.payments = state.payments ∧ next.generation = state.generation := by
  unfold claim at h
  split at h
  · rename_i guard
    rcases guard with ⟨hs, ht, hd, hr, hp⟩
    cases h
    simp [observe, hs, ht, hd, hr]
    omega
  · contradiction

theorem repeated_claim_refused {state : State} {now request : Nat} {scopeOK : Bool}
    (inLedger : request ∈ state.claims) : claim state now request scopeOK = none := by
  simp [claim, inLedger]

theorem exhausted_refused {state : State} {now request : Nat} {scopeOK : Bool}
    (exhausted : state.remaining = 0) : claim state now request scopeOK = none := by
  simp [claim, exhausted]

theorem one_use_exhausted {state next : State} {now request : Nat} {scopeOK : Bool}
    (oneUse : state.remaining = 1) (h : claim state now request scopeOK = some next) :
    next.remaining = 0 := by
  have spent := (claim_commits h).2.2.2.2.2.1
  omega

theorem renew_commits {state next : State} {now payment generation deadline limit : Nat}
    {verified scopeOK : Bool}
    (h : renew state now payment generation deadline limit verified scopeOK = some next) :
    verified = true ∧ scopeOK = true ∧ payment ∉ state.payments ∧ payment ∈ next.payments ∧
      state.generation < next.generation ∧ state.deadline < next.deadline ∧
      next.remaining = next.limit ∧ next.claims = state.claims := by
  unfold renew at h
  split at h
  · rename_i guard
    rcases guard with ⟨hv, hs, _, hp, hg, _, hd, _⟩
    cases h
    simp [observe, hv, hs, hp, hg, hd]
  · contradiction

theorem repeated_payment_refused {state : State} {now payment generation deadline limit : Nat}
    {verified scopeOK : Bool} (seen : payment ∈ state.payments) :
    renew state now payment generation deadline limit verified scopeOK = none := by
  simp [renew, seen]

theorem unverified_payment_refused (state : State) (now payment generation deadline limit : Nat)
    (scopeOK : Bool) : renew state now payment generation deadline limit false scopeOK = none := by
  simp [renew]

theorem release_authorized {state : State} {now generation : Nat}
    (h : release state now generation = true) :
    state.highWater ≤ now ∧ now < state.deadline ∧ generation = state.generation := by
  simpa [release] using h

theorem expired_release_refused {state : State} {now generation : Nat}
    (expired : state.deadline ≤ now) : release state now generation = false := by
  simp [release, Nat.not_lt.mpr expired]

theorem stale_release_refused {state : State} {now generation : Nat}
    (stale : generation ≠ state.generation) : release state now generation = false := by
  simp [release, stale]

theorem clock_rollback_refused {state : State} {observed now generation : Nat}
    (backward : now < observed) : release (observe state observed) now generation = false := by
  have : ¬ (observe state observed).highWater ≤ now := by
    have bound : observed ≤ (observe state observed).highWater := Nat.le_max_right _ _
    omega
  simp [release, this]

/-- Any number of accepted claims stays within the paid budget. -/
inductive Uses : State → Nat → State → Prop where
  | zero (state) : Uses state 0 state
  | more {initial middle next count now request scopeOK}
      (before : Uses initial count middle) (accepted : claim middle now request scopeOK = some next) :
      Uses initial (count + 1) next

theorem use_budget {initial next : State} {count : Nat} (uses : Uses initial count next) :
    count + next.remaining = initial.remaining := by
  induction uses with
  | zero => simp
  | more _ accepted ih =>
    have spent := (claim_commits accepted).2.2.2.2.2.1
    omega

end TclMesh.License
