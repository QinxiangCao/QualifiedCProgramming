# IEEE Floating-Point Support

Representation and proof support between AFP IEEE floating point and
`SimpleC_SL.FloatLib` through the following interfaces.

- `IEEE754Compat_Core`: formats, encodings, and rounding correspondences.
- `IEEE754Compat_Generic`: the generic interface used by FloatLib.

Public source-facing names remain in FloatLib. Valid NaN payloads, signed zeros,
rounding modes, and range conditions remain explicit. Printer normalization does
not preserve every original bit pattern.

Use the pinned [AFP release](../../../afp.lock.json). Downstream builds reuse a valid
support heap when its inputs have not changed.

## Build

From the QCP repository root:

```powershell
.\scripts\build-isabelle.ps1 -Session SimpleC_IEEE_Support
```

```sh
sh scripts/build-isabelle.sh build SimpleC_IEEE_Support
```
