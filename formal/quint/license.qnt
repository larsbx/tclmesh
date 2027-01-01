// One fixed artifact and language scope. A committed claim survives restart.
// Only a successful finish returns plaintext to the authenticated caller.
module license {
  type State = {
    time: int, watermark: int, generation: int, deadline: int,
    limit: int, remaining: int, issued: int, payments: Set[int], claims: Set[int],
    pending: int, reply: str,
  }
  var s: State

  action init = s' = {
    time: 1, watermark: 0, generation: 0, deadline: 0,
    limit: 0, remaining: 0, issued: 0, payments: Set(), claims: Set(),
    pending: 0, reply: "none",
  }

  action restart = s' = { ...s, pending: 0, reply: "restart" }

  action clock(now: int): bool =
    s' = { ...s, time: now, reply: "clock" }

  action renew(payment: int, generation: int, deadline: int, limit: int,
               verified: bool, scoped: bool): bool =
    if (not(verified and scoped) or s.time < s.watermark)
      s' = { ...s, reply: "denied" }
    else if (s.payments.contains(payment) or generation != s.generation + 1
             or deadline <= s.time or deadline <= s.deadline or limit <= 0)
      s' = { ...s, watermark: s.time, reply: "denied" }
    else
      s' = { ...s, watermark: s.time, generation: generation, deadline: deadline,
             limit: limit, remaining: limit, issued: 0,
             payments: s.payments.union(Set(payment)), reply: "renewed" }

  action claim(request: int, scoped: bool): bool =
    if (s.time < s.watermark or s.pending != 0)
      s' = { ...s, reply: "denied" }
    else if (not(scoped) or s.time >= s.deadline or s.remaining == 0
             or s.claims.contains(request))
      s' = { ...s, watermark: s.time, reply: "denied" }
    else
      s' = { ...s, watermark: s.time, remaining: s.remaining - 1,
             issued: s.issued + 1, claims: s.claims.union(Set(request)),
             pending: s.generation, reply: "claimed" }

  action finish: bool =
    if (s.pending == 0 or s.time < s.watermark)
      s' = { ...s, pending: 0, reply: "denied" }
    else
      s' = { ...s, watermark: s.time, pending: 0,
             reply: if (s.time < s.deadline and s.pending == s.generation)
                    "released" else "denied" }

  val budget = s.remaining >= 0 and s.issued + s.remaining == s.limit
  val releaseInTerm = s.reply == "released" implies
    (s.time == s.watermark and s.time < s.deadline and s.issued > 0)
  val oneGenerationPerPayment = s.payments.size() == s.generation
  val safe = budget and releaseInTerm and oneGenerationPerPayment

  action step = any {
    restart, finish, clock(1), clock(2), clock(3), clock(4), clock(5),
    claim(1, true), claim(2, true), claim(3, true), claim(3, false),
    renew(1, 1, 3, 1, true, true), renew(2, 2, 5, 2, true, true),
    renew(1, 2, 5, 2, true, true), renew(2, 2, 5, 2, false, true),
    renew(2, 2, 5, 2, true, false),
  }

  run oneUseTest = init
    .then(renew(1, 1, 3, 1, true, true))
    .then(claim(1, true)).expect(s.reply == "claimed" and s.remaining == 0)
    .then(finish).expect(s.reply == "released")
    .then(claim(2, true)).expect(s.reply == "denied" and safe)

  run deadlineAndRestartTest = init
    .then(renew(1, 1, 3, 2, true, true))
    .then(claim(1, true)).then(restart)
    .then(claim(1, true)).expect(s.reply == "denied" and s.remaining == 1)
    .then(claim(2, true)).then(clock(3))
    .then(finish).expect(s.reply == "denied" and s.watermark == 3)
    .then(restart).then(clock(2))
    .then(claim(3, true)).expect(s.reply == "denied" and safe)

  run verifiedRenewalTest = init
    .then(renew(1, 1, 3, 1, true, true))
    .then(claim(1, true))
    .then(renew(1, 2, 5, 2, true, true)).expect(s.reply == "denied")
    .then(renew(2, 2, 5, 2, false, true)).expect(s.reply == "denied")
    .then(renew(2, 2, 5, 2, true, true)).expect(s.reply == "renewed")
    .then(finish).expect(s.reply == "denied")
    .then(claim(1, true)).expect(s.reply == "denied" and s.remaining == 2)
    .then(claim(2, true)).then(finish).expect(s.reply == "released" and safe)
}
