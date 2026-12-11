# Backward jumps in time scale continuation: a finite dimensional estimate and a Banach space counterexample

John M. Davis · December 10, 2026

[Read the note (PDF)](paper/backward-jumps-822.pdf) · [LaTeX source](paper/backward-jumps-822.tex) · [Lean axiom audit](audit.txt)

This companion to Bohner and Peterson’s Corollary 8.22 proves the predecessor estimate in finite dimension. On the integer time scale, a regressive equation on a separable infinite dimensional Banach space has a bijective jump map. Its unique predecessor of zero has norm 2, exceeding the predicted displacement bound of 3/4. The orbit exists at every integer time.

## Verification

The three companion modules are [ScalarContinuation.lean](ScalarContinuation.lean), [FiniteDimensionalContinuation.lean](FiniteDimensionalContinuation.lean), and [InfiniteDimensionalCounterexample.lean](InfiniteDimensionalCounterexample.lean). The Lake project pins [AFTS revision 28a1f474](https://github.com/timescales-lean/TimeScales/tree/28a1f47482f58a00d91088b7914eacc8bb51e6c1) and uses Lean 4.36.0. From the repository root, run

~~~sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
~~~

[Audit.lean](Audit.lean) prints the axiom dependencies for the scalar and finite dimensional results, Brouwer’s theorem, and twelve declarations for the counterexample. It also checks the completeness and separability instances.

The five files in [FixedPointTheorems](FixedPointTheorems) come from [harfe/fixed-point-theorems-lean4 at 93a3eed3](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c). Their [MIT license](FixedPointTheorems/LICENSE) is included.

## License

The code is released under the Apache 2.0 license (see [LICENSE](LICENSE)), except the files in
[FixedPointTheorems](FixedPointTheorems), which keep their MIT license. The note in `paper/` is
released under CC BY 4.0.
