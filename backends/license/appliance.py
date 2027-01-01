"""Linux device adapters for the offline BizKit pilot."""

from datetime import datetime, timezone
import fcntl
import os
from pathlib import Path
import re
import struct
import subprocess


class HardwareUnavailable(Exception):
    """The provisioned TPM could not confirm the ledger state."""


class ClockUnavailable(Exception):
    """The battery-backed UTC clock could not establish valid time."""


# Linux asm-generic _IOR encoding and <linux/rtc.h> on ARM64 and x86-64.
RTC_VL_READ = 0x80047013
RTC_RD_TIME = 0x80247009


def rtc_seconds(device):
    try:
        with open(device, "rb", buffering=0) as clock:
            value = fcntl.ioctl(clock, RTC_RD_TIME, bytes(36))
            status = struct.unpack("=I", fcntl.ioctl(clock, RTC_VL_READ, bytes(4)))[0]
            if status:
                raise ClockUnavailable
            second, minute, hour, day, month, year, *_ = struct.unpack("=9i", value)
            return int(datetime(year + 1900, month + 1, day, hour, minute, second,
                                tzinfo=timezone.utc).timestamp())
    except (OSError, ValueError, OverflowError) as exc:
        raise ClockUnavailable from exc


class NvAnchor:
    """A dedicated SHA-256 TPM NV extend index and its enrolled starting value."""

    def __init__(self, index, credentials, *, tcti="device:/dev/tpmrm0", tools_dir=Path("/usr/bin")):
        if not re.fullmatch(r"0x01[0-9a-f]{6}", index):
            raise HardwareUnavailable
        self.index = index
        self.credentials = Path(credentials)
        self.tcti = tcti
        self.tools_dir = tools_dir

    def _command(self, command, *args, data=None):
        try:
            # Use the local device explicitly. In particular, an environment
            # variable cannot redirect the appliance to a remote TPM service.
            return subprocess.run(
                [self.tools_dir / f"tpm2_{command}", "-T", self.tcti,
                 "-P", f"file:{self.credentials / 'nv.auth'}", *args, self.index],
                input=data, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                env={"PATH": os.defpath}, check=True, timeout=15,
            ).stdout
        except (OSError, subprocess.SubprocessError) as exc:
            raise HardwareUnavailable from exc

    def seed(self):
        try:
            value = (self.credentials / "nv.seed").read_bytes()
        except OSError as exc:
            raise HardwareUnavailable from exc
        if len(value) != 32 or value == bytes(32):
            raise HardwareUnavailable
        return value

    def read(self):
        value = self._command("nvread", "-s", "32")
        if len(value) != 32:
            raise HardwareUnavailable
        return value

    def extend(self, digest):
        self._command("nvextend", "-i", "-", data=digest)
