# A twelve-qubit counterexample in Lean

[Disjoint/Example.lean](Disjoint/Example.lean) proves `PauliTiling.no_positive_constant`. It rules out any positive lower-bound constant for all unit vectors on the register consisting of two six-bit strings. [The proof report](verification.txt) lists all 40 checked statements and the axioms appearing in each. The proof tables reduce in Lean's kernel.

## Correspondence with the paper

* [Six](Disjoint/Six.lean) uses two explicit maps on six-bit words. The separating mask certifies disjoint nonzero horizontal differences. A bijection proof gives the tiling. Other tables provide spanning and nonperiodicity witnesses. The squared phases are specified by `negAt`. Running [certificates.py](../certificates.py) checks the tables against the finite-field construction. The proof in Lean checks their required properties directly.
* [Peaks](Disjoint/Peaks.lean) defines a row by an XOR shift and a Boolean sign mask with multiplicative character law. These are precisely the binary additive characters. In a binary basis each character is determined by the signs it assigns to the twelve coordinate vectors. The representatives differ from Hermitian Pauli strings by scalars of modulus one, immaterial to all squared norms. `amp` uses conjugation when its last parameter is false and a transpose when it is true. `psi` has modulus 1/8 on its graph and zero elsewhere.
* [Diagonal](Disjoint/Diagonal.lean) uses the tiling to make the ordinary diagonal products vanish. A negative term and a positive term cancel in every diagonal row relevant to the strict bound. The twist at indices 1, 59 and 58 excludes a unit transpose peak. Shifted disjointness is handled separately.
* [Example](Disjoint/Example.lean) omits the identity only from ordinary expectations. Including skew-symmetric rows in the transposed maximum leaves it unchanged because the corresponding amplitudes vanish. `witness` proves unit norm, zero overlap, and a joint peak strictly below one. The final theorem rules out equation (1) of the paper for this finite register.

The formal statements concern this pair. The exact maximum 1/16, the other dimensions, the stability theorem and the identification of the finite-field formulas with their tables are outside the formal claim.

## Rebuild

Use the Lean version and mathlib revision pinned in this directory. In this directory, with Python 3.10 or newer, run

```sh
lake update
lake exe cache get
lake env python verify.py --report local-verification.txt
```

For an existing build of the same mathlib revision, set LEAN_PATH to the compiled dependencies and supply the matching executable with `python verify.py --lean /path/to/lean --report local-verification.txt`. The verifier copies the proof sources into an empty directory, rebuilds with warnings treated as errors, and inspects the axiom dependencies of each named theorem. It accepts only the standard axioms of propositional extensionality, classical choice and quotient soundness.
