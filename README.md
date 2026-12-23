# Complete invariants and canonical forms

When is assigning a label to an equivalence class as powerful as choosing a representative from it? For equivalence relations on finite binary strings, the answer in polynomial time is **exactly when P equals NP**. The equivalence holds relative to every decision oracle. Whether P equals NP remains open.

This Lean development covers Theorem 2.1 of David Ganz, [*Invariants versus Canonical Forms*, version 2](https://hexagonmath.org/2612.00981v2), including the fixed SAT relation. The [statement file](Challenge.lean) contains the definitions and seven declarations for independent comparison. The [solution](Solution.lean) imports the proofs. The project uses the namespace `Mathproof.FortnowGrochow`.

## Canonization relative to an oracle

A complete invariant assigns identical labels exactly to equivalent inputs. A canonical form must also choose a member of the class. A shortlex form chooses its shortest member, breaking ties lexicographically with zero before one. The classes Ker, CF and LexEq require these three functions, respectively, to be computable in polynomial time. PEq requires a polynomial-time test of equivalence.

For each decision oracle A, [the main theorem](Canonization/MainTheorem.lean) proves the following four statements equivalent.

- Pᴬ = NPᴬ
- PEqᴬ = LexEqᴬ
- CFᴬ = Kerᴬ
- LexEqᴬ = CFᴬ

The empty oracle gives the ordinary equivalence. In particular, CF = Ker implies P = NP. No oracle separates P from NP while equating CF and Ker, including when Ker also equals PEq. These are the three parts of [Fortnow and Grochow, Open Question 5.10](https://arxiv.org/abs/0907.4775).

[Shortlex search](Canonization/ShortlexSearch.lean) first finds the smallest feasible length, then extends a feasible prefix one bit at a time. In the converse direction, [padded anchors](Canonization/PaddedAnchor.lean) let a single relation encode arbitrarily large padding exponents before a candidate canonical form is chosen. Its running-time bound then determines the exponent used to distinguish the cases.

## A fixed relation with finite classes

The [invariant](Canonization/FixedSATDefs.lean) labels a correctly padded anchor and every valid witness record with the same header alike. All other records have individual labels. A header fixes the instance and exponent, and witnesses have length bounded by the instance length, so every class is finite.

The [SAT definition](Challenge.lean#L265-L286) uses binary 3-CNF with **bounded witnesses**. For an input of length *n*, each variable index is a zero-based position in a witness of at most *n* bits. If the position is missing, the literal evaluates to false for either sign. For example, the single clause (x₆₁ ∨ x₆₂ ∨ x₆₃) with six-bit indices has a 28-bit encoding. It is satisfiable in the usual sense, but no allowed witness reaches any of those positions.

[Cook–Levin](Canonization/CookLevin.lean) reduces every NP language to this bounded-witness language and proves that it is in P exactly when P equals NP. The [fixed-relation theorem](Canonization/FixedSATTheorem.lean) proves that the relation belongs to Ker, that it belongs to CF exactly when P equals NP, and that **any** polynomial-time canonical form for it yields a polynomial-time witness extractor for this same language. The extraction guarantee applies to inputs with a bounded witness and does not extend to every satisfiable formula the decoder accepts.

The complete invariant is computed by a [logspace transducer](Canonization/FixedSATLogSpace.lean) and by a [uniform circuit family](Canonization/CircuitConclusion.lean) of depth at most 12. The [models](Canonization/LogSpaceAC0.lean) specify how work space is counted and how masks select the output bits. Eight bit-costed register programs describe the circuit family on valid indices. The uniformity claim uses that explicit definition. A general simulation theorem relating it to other definitions of DLOGTIME is outside the formalization.

## Verification

Use Lean 4.36.0 with the committed Lake manifest. From the repository root run

```sh
lake exe cache get
lake build
```

The Challenge intentionally leaves its seven proof bodies open. The solution imports no Challenge declarations. On Linux, with Bubblewrap installed and unprivileged user namespaces available, run the same comparison as CI.

```sh
bash scripts/verify-comparator.sh
```

[Comparator configuration](comparator.json) selects the seven statements. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. [Formalization metadata](formalization.yaml) records the source correspondence and the use of AI assistance.

## Provenance and license

The proof modules in [Canonization](Canonization) port the earlier Lean 4.33 development to Lean 4.36 and separate circuit construction, evaluation and uniformity. The [PlanarHom](PlanarHom) modules and oracle definitions in the Challenge adapt Chenghua Liu and Boning Meng's [Lean release](https://github.com/liuchliuch/planar-homomorphisms-lean/tree/9428e8f8abc4ce6ee4d6e3b484675afdd2330df8) accompanying [*A Dichotomy for Planar Graph Homomorphisms with Nonnegative Weights*](https://arxiv.org/abs/2610.05412). Changes include module boundaries, encoding interfaces and proof repairs for Mathlib 4.36. References to upstream model documentation in those modules refer to [the original project](https://github.com/liuchliuch/planar-homomorphisms-lean/blob/9428e8f8abc4ce6ee4d6e3b484675afdd2330df8/docs/SEMANTICS.md).

The verification scripts follow the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate). This repository is distributed under [Apache-2.0](LICENSE).
