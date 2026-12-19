# Principles of Induction Logging — Chapter 1 (Lean 4 formalization)

This repository contains:

- `CHAPTER_1_Principles.md` — a Chinese manuscript organising the axioms,
  definitions and theorems of Chapter 1 (*Basic electromagnetic laws and
  Maxwell's equations*) of Kaufman & Dashevsky, *Principles of Induction
  Logging* (Elsevier, 2003), with the book's equation numbers.
- `Chapter1/` — a Lean 4 / Mathlib formalization of the formalizable content
  of that manuscript.
- `FORMALIZATION.md` — the book-equation ↔ Lean-declaration map, including a
  list of items that are stated in the manuscript but not formalized.
- `pdf/Principles-of-Induction-Logging.pdf` — source PDF.

> `Code/`, `pdf/` and `text/` are local materials excluded from version control
> by `.gitignore`; they are not published with the repository.

## Build

```bash
lake build
```

Requirements: Lean 4 `v4.33.1` (see `lean-toolchain`) and a local checkout of
Mathlib at `../mathlib4` (path dependency in `lakefile.toml`).

The proofs contain no `sorry`, `admit`, or `axiom`.

## 3D induction-logging forward modeller (`Code/`)

`Code/` contains a standalone Fortran/CMake project, `Induction3D`, that solves a
quasistationary 3D volume-integral equation for magnetic-dipole induction tools
in a uniform conductive background with rectangular conductivity anomalies.  It
builds with Intel `ifx`, includes CTest checks, three example inputs, an
independent Python validation driver and Chinese documentation.  See
[`Code/README.md`](Code/README.md) for the physical scope, build/run commands
and validation results.

## License

Released under the [MIT License](LICENSE).
