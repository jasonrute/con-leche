# The lean4lean-model bridge: Carneiro's hypothesis implies ConLeche's

A separate Lake package (task #204) proving, in Lean, that the
large-cardinal hypothesis of Mario Carneiro's
[lean4lean-model](https://github.com/digama0/lean4lean-model) implies
ConLeche's `SetTheory` interface (`ConLeche/SetTheory/Core.lean`) —
which is now stated in **first-order** form: ZF⁻ (extensionality,
pairing, union, power set, regularity, the replacement *scheme* as a
meta-level scheme over relations) plus an ω-chain of Grothendieck
universes (`ConLeche.IsUniverse`, five first-order closure clauses).

It is a **separate package on purpose**: the ConLeche libraries never
acquire a Mathlib dependency (build time, trust surface, layering).  The
main repository's `lake build` and gates do not see this directory.

## Building

```sh
cd bridge/lean4lean-model
lake build          # `lake update` was already run; the manifest is committed.
```

The first build fetches Mathlib's oleans automatically (Mathlib's
post-update hook runs `cache get`; if it did not, run `lake exe cache
get` first).  `lean-toolchain` is a copy of the repository's; Mathlib is
pinned to the matching tag (`v4.36.0`).  `ConLeche.SetTheory.Core` is built
from `../..` by the path `require`.  Everything lands in this
directory's `.lake` (gitignored).

## Contents

`ConLecheBridge/Carneiro.lean`:

* `ConLecheBridge.OmegaInaccessibles` — **Carneiro's hypothesis, verbatim**
  from `Lean4LeanModel/Consistency.lean`:

  ```lean
  def OmegaInaccessibles : Prop :=
    ∃ κ : ℕ → Cardinal.{u}, StrictMono κ ∧ ∀ n, (κ n).IsInaccessible
  ```

  His file is internal to his repository (which also depends on
  lean4lean), so the definition is transcribed, not imported; the text
  and the Mathlib notions (`Cardinal.IsInaccessible`, `StrictMono`) are
  identical.  His theorem is
  `consistency (_ : OmegaInaccessibles.{u}) {env : VEnv} (_ : env.WF) (U : Nat) :
  ¬ ∃ e, env.HasType U [] e Term.false` (sorried there, pending his
  model construction).

* `isUniverse_vonNeumann : κ.IsInaccessible → ConLeche.IsUniverse (· ∈ ·) (V_ κ.ord)`
  — Mathlib's von Neumann stage at an inaccessible satisfies the five
  first-order closure clauses.  Transitivity, subset closure, power-set
  closure (`rank_powerset` + `IsSuccLimit.succ_lt`) and union closure
  (`rank_sUnion_le`) are direct Mathlib computations.  The fibre-wise
  replacement clause is where inaccessibility enters: the image of a
  member `a ∈ V_ κ.ord` under a functional relation with values in
  `V_ κ.ord` is a subset of `V_ κ.ord` (the values are members), and its
  cardinality is `< κ`: `card a ≤ card (V_ (rank a)) = preBeth (rank a)
  < κ` by **strong limitness** (`card_lt_of_mem_vonNeumann`), hence
  `card (image f a) ≤ card a < κ` (`card_image_le`), so by
  **regularity** (`rank_lt_ord_of_card_lt`: fewer than `κ` ordinals
  below `κ.ord` are bounded below `κ.ord`) the image is a member
  (`mem_vonNeumann`).

* `setTheoryOfChain κ hmono hinacc : ConLeche.SetTheory ZFSet.{u}` — the
  explicit instance: ZF⁻ fields from Mathlib (`ZFSet.ext`, `{a, b}`,
  `⋃₀`, `powerset`, `mem_wf`, and the replacement scheme via `image`
  under `Classical.allZFSetDefinable`), `univChain n := V_ (κ n).ord`.

* `carneiro_implies_conleche : OmegaInaccessibles.{u} → Nonempty (Σ V : Type (u + 1), ConLeche.SetTheory V)`.

* Axiom pin (`#guard_msgs in #print axioms`): `propext`,
  `Classical.choice`, `Quot.sound` — nothing else.

Nothing beyond Carneiro's hypothesis was needed: `ℵ₀ < κ` is used only
to make `κ.ord` a limit ordinal (for `powerset y ∈ V_ κ`), regularity
and strong limitness exactly as described above.

`ConLecheBridge/FirstOrderZFC.lean`:

* `LSet` — the first-order language of pure set theory `L = {∈}` via
  Mathlib's `FirstOrder.Language` (one binary relation symbol, no
  function symbols), with the membership atom `memF` and the
  structure-level predicate `Mem M`.

* `ZFC : LSet.Theory` — ZFC as a first-order theory in `LSet`: the
  eight axioms as `Sentence`s (`extensionality`, `emptySet`,
  `pairing`, `unionAxiom`, `powerSet`, `infinity`, `foundation`,
  `choice` — the last in pair-free transversal form
  `∀A, (∀B ∈ A, ∃y, y ∈ B) → ∃C, ∀B ∈ A, ∃!y, y ∈ B ∧ y ∈ C`) plus
  the separation and replacement **schemas** as sets of sentences
  (`sepSchema`, `repSchema`, one sentence per formula with
  parameters).

* `inacc n` — the sentence "there exist `n` nested Grothendieck
  universes" `U₀ ∈ U₁ ∈ … ∈ Uₙ₋₁`, each `Uᵢ` satisfying the
  first-order universe clauses `isUnivFO` (the clauses of
  `ConLeche.IsUniverse` except the meta-level fibre-replacement
  clause); `ZFCInacc := ZFC ∪ Set.range inacc` is ZFC +
  `{n inaccessibles | n ∈ ω}`, with `n` inaccessibles encoded as `n`
  nested universes — the form the `SetTheory` interface consumes
  (`univChain`).

* Extraction theorems `ext_of_ZFC`, `pairing_of_ZFC`, `union_of_ZFC`,
  `power_of_ZFC`, `regularity_of_ZFC`: the corresponding `SetTheory`
  fields of a model `M ⊨ ZFC`, proved from the axiom sentences via
  `hZFC.realize_of_mem`.

* **Definable replacement, axiom-free** — `ConLeche.SetTheory.Form`
  (in the Mathlib-free `ConLeche` package) is the internal type of
  first-order `L = {∈}` formulas; `toBF`/`realize_toBF` embed it into
  Mathlib's `LSet.BoundedFormula`, and `toParam`/`realize_toParam` turn
  its free variables into parameters.  `repl_of_ZFC` reads one instance
  of `repSchema` off `M ⊨ ZFC` (each `repInst` is standard ZF
  replacement, with the functionality antecedent `∀z ∈ A, ∃!y, φ(z,y,p)`),
  and
  `replF_of_ZFC_model (hZFC : M ⊨ ZFC) (n) (φ : ConLeche.Form (n + 2))
  (p : Fin n → M) (a : M) (hfun : ∀ x ∈ a, ∃! y, Form.Realize (Mem M)
  (Form.cons2 x y p) φ) : ∃ b, ∀ y, Mem M y b ↔ ∃ x, Mem M x a ∧
  Form.Realize (Mem M) (Form.cons2 x y p) φ` is the full **definable**
  replacement scheme, proved with NO bridge axiom (axiom pin
  `#guard_msgs in #print axioms`: only `propext`, `Classical.choice`,
  `Quot.sound`).  This is exactly the new `SetTheory.replF` field
  (`ConLeche/SetTheory/Core.lean`), supplied axiom-free by both bridge
  instances (`setTheory_of_ZFC_model` from `repSchema`,
  `setTheoryOfChain` from `ZFSet.image` under
  `Classical.allZFSetDefinable`), with the derived definable
  separation/image `sepF`/`imageF` in `ConLeche/SetTheory/Derive/Sep.lean`.
  Removing the `replScheme_of_ZFC_model` bridge axiom means migrating
  the `SetTheory.repl` (`sep`/`image`) call sites to this `Form`-based
  scheme.

* `setTheory_of_ZFC_model (hZFC : M ⊨ ZFC) (hInacc : ∀ n, M ⊨ inacc n) :
  ConLeche.SetTheory M` — turns a first-order model of
  `ZFCInacc` into ConLeche's `SetTheory` interface.

* `no_False_declaration_first_order` — **the main theorem restated in
  first-order ZFC**: if `M ⊨ ZFC + {n inaccessibles | n ∈ ω}`,
  con-leche cannot accept a file declaring a theorem of type `False`.
  Proved by `setTheory_of_ZFC_model` + `ConLeche.no_False_declaration`;
  the same instance restates `ConLeche.model_exists`.

* Two documented **bridge axioms** close the gap between a first-order
  theory in `L = {∈}` and the meta-level `SetTheory` scheme (the same
  gap as the `AXIOM_AUDIT.md` axioms in
  `jasonrute/lean-intended-semantics`):
  `replScheme_of_ZFC_model` (the meta-level scheme over all
  `p : M → M → Prop`; the definable scheme `replF_of_ZFC_model` above is
  already a theorem) and `exists_univChain_of_inacc` (extracting a
  coherent ω-chain of universes with the meta-level clause-5
  replacement from the `inacc n` sentences).  Axiom pin
  (`#guard_msgs in #print axioms`):
  `propext`, `Classical.choice`, `Quot.sound`, plus the two bridge
  axioms — nothing else.

## The converse

The briefing for this task expected the converse to fail, with `H(κ)`
for a *singular* strong-limit `κ` (hereditarily `< κ`-sized sets) as a
universe that is not a `V_λ` for `λ` inaccessible.  **That
countermodel is wrong.**  Take `κ = ℶ_ω` and `y = {V_{ω+n} | n < ω}`:
every member is in `H(κ)` (`|TC(V_{ω+n})| = ℶ_n < κ`), so `y ⊆ H(κ)`;
but `|TC(y)| = ℶ_ω = κ`, so `y ∉ H(κ)`; and `|y| = ℵ₀ ≠ κ = |H(κ)|`, so
`y` is not equinumerous with `H(κ)`.  The old Tarski-form clause fails
for it.

The same argument shows the five first-order clauses are the right
strength: a fibre-wise replacement image of a member is *small*
(cardinality `< κ`), which regularity turns into membership, so
singular strong limits are excluded just as before.  In fact, over any
model with the ambient cardinal arithmetic, a transitive universe
satisfying the five clauses is `∅`, `V_ω`, or `V_κ` with `κ` strongly
inaccessible; applied to ConLeche's chain, `univChain (n + 2)` is
`V_{κ_n}` for a strictly increasing sequence of inaccessibles (the
bottom two may be `∅` and `V_ω`), so the two hypotheses are
**equivalent up to that shift**.  The converse is not mechanized here
(the counting argument needs a lower bound on the number of small
subsets that Mathlib does not provide off the shelf); it is recorded
in `DESIGN.md` as a follow-up.

## CI

Not part of the default gates.  `.github/workflows/bridge.yml` builds
it on demand (`workflow_dispatch`) and on pushes touching `bridge/**` or
`ConLeche/SetTheory/Core.lean`.
