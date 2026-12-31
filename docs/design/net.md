<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> Network sockets, as two capabilities</h1>

**Status: capabilities reserved and proved safe by construction.** The VM side is
`hol/netCapsScript.sml`; the raw-socket handler lives in the host runner.

A program reaches the network the same way it reaches a file or the clock: through a
capability number it must declare and the host must grant. No new instruction and no new
machine model — a socket operation is a `hostio` call (opcode 65, see
[host-data.md](host-data.md)) on a net capability, so every byte crosses through the
host-owned `io_buf` and the host never sees the instance's memory.

## The two capabilities

| # | capability | sockets |
|---|---|---|
| 11 | `CAP_NET_TCP` | stream (TCP) |
| 12 | `CAP_NET_UDP` | datagram (UDP) |

They follow the base registry (1 stdout, 2 stdin, 3–5 window, 6 entropy, 7 monotonic
clock, 8 wall clock, 9 args) and the file capability (10). Capability 13 (`CAP_FHE`) is
the opt-in FHE host word capability, compiled only under `#ifdef NF_FHE` and absent from
the default runner (see [homomorphic.md](homomorphic.md)). All sit within the 16-slot
allow table (slots 14 and 15 are free).

v1 is plain, unencrypted sockets: the host side does raw socket calls only — no TLS, no
certificate validation, no record parser. The VM-side capability is agnostic to this: it
is byte-in, byte-out, so a later verified-TLS effort is a host-side addition that needs
no VM-side change.

## Why net needs no new proof

The machine traps a `hostio` on an ungranted capability (`BadCap`) before the host runs,
copies input into `io_buf`, bounds every transfer by `io_cap`, and writes nothing when
the host over-answers — all generically over the capability number. So the proved
isolation holds for a net capability with no new escape-safety theorem. `netCapsScript.sml`
records this by instantiating the generic results at caps 11 and 12:

- an ungranted net call traps `BadCap` and the host never runs;
- a granted net call hands the host exactly the input range and, on success, changes only
  `r0`, `r1`, the output range and the world;
- a net handler that answers past its limit traps `HostFault` and writes nothing;
- the loader grants a net capability only if the host's allow table permits it, and never
  one the program did not request;
- for every accepted, granted file: its net capabilities obey the allow table, its memory
  stays confined, and every run terminates — whatever the sockets do.

## The host call

One host declaration per capability, each lowering to `hostio`:

```
host panic i64 netTcp(panic i64 arg, read panic u8[] inp, edit panic u8[] out) = 11;
host panic i64 netUdp(panic i64 arg, read panic u8[] inp, edit panic u8[] out) = 12;
```

Register use follows the `hostio` ABI, the same shape as the file capability:

- `arg` → `r5`, the op-selector word (layout below).
- `inp` → `r1` address / `r2` length — input bytes (an address blob, a payload, or a
  listen backlog).
- `out` → `r3` address / `r4` limit — output bytes (received payload, or an accepted
  peer-address blob); `r4` is the capacity.
- return → `r0`: a handle or a byte count on success (≥ 0), or a negative error code.

The output byte count is not surfaced separately; `r0` carries the count, and the caller
reads `out[0 .. r0]`. A probe call with `r4 = 0` returns the total the call would need, so
the caller can size its buffer. The VM faults when the host returns more than `r4`, so the
host clamps its output to `r4`.

### `r5` op-selector word

`arg = op + flags * 256 + handle * 65536`

| bits | field | meaning |
|---|---|---|
| 0..7 | `op` | the operation (tables below) |
| 8..15 | `flags` | socket options; reserved 0 in v1 |
| 16..47 | `handle` | socket handle for operations on an open socket; 0 for create operations |
| 48..63 | — | reserved 0 |

A socket handle has the same shape as a file handle, assigned by the host. `connect` and
`bind` create a socket and return its handle in `r0`; `send`/`recv`/`close`/`listen`/
`accept` take the handle in `r5`.

## TCP operations (capability 11)

| op | name | handle in `r5` | input | output | return |
|----|------|----------------|-------|--------|--------|
| 1 | connect | — | address blob | — | handle ≥ 0, or −err |
| 2 | send | yes | data bytes | — | bytes sent, or −err |
| 3 | recv | yes | — | buffer | bytes received (0 = peer closed), or −err |
| 4 | close | yes | — | — | 0, or −err |
| 5 | bind | — | local address blob | — | handle ≥ 0, or −err |
| 6 | listen | yes | 8-byte backlog, LE | — | 0, or −err |
| 7 | accept | yes (listener) | — | peer-address blob | new handle ≥ 0, or −err |

`connect` is the client path; `bind` then `listen` then `accept` is the server path.
Backlog is passed as input bytes rather than a flag so it is not capped at 255.

## UDP operations (capability 12)

| op | name | handle in `r5` | input | output | return |
|----|------|----------------|-------|--------|--------|
| 1 | bind | — | local address blob | — | handle ≥ 0, or −err |
| 2 | sendto | yes | [address blob][payload] | — | bytes sent, or −err |
| 3 | recvfrom | yes | — | [address blob][payload] | total bytes, or −err |
| 4 | close | yes | — | — | 0, or −err |

A datagram carries its peer address alongside the payload in `io_buf`; this is a buffer
layout, not a change to the `r5` word.

## Address blob

`[family:u8][port:u16 LE][addrlen:u8][addr bytes]`, with family 4 for IPv4 (4 address
bytes) and 6 for IPv6 (16 address bytes). The address is numeric: name resolution is not
in the trusted base, so the program resolves names itself and passes a resolved address.
The host checks the address against the grant's allowlist before the socket call.

## Error codes

A negative return is an error, parallel to the file capability's:

−1 refused · −2 unreachable · −3 denied (allowlist) · −4 reset · −5 closed · −6 timedOut ·
−7 wouldBlock · −8 addrInUse · −9 tooMany · −10 tooLarge · −11 badAddr · any other
negative → `other(code)`.

## Grant and blocking

A net grant carries an allowlist of host:port endpoints (for `connect`) and ports (for
`listen`), enforced host-side, plus `limit net N` — the most simultaneous connections the
instance may hold. The allow table keeps the VM's view as `granted : num -> bool` per
capability, so the allowlist is host state, not VM state.

Socket calls are synchronous and blocking: `send`, `recv` and `accept` return when the
operation completes, matching the proved synchronous `hostio` model.
