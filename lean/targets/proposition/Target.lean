import Mathlib

/- Definitions adapted from TrureTuring (Apache-2.0).
   D5/S3/VertexAlgebra/Sectors/VBKMPresentation.lean
   at revision 1161e97e2525bf5f234321685d4420c8c52f30a4. -/

universe u

noncomputable local instance (p : Prop) : Decidable p :=
  Classical.propDecidable p

structure ZverykC48.EnhancedCartanData (I J H V : Type u)
    [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V] where
  pairing : H →ₗ[ℂ] V →ₗ[ℂ] ℂ
  coroot : I → H
  root : I → V
  degree : J → H
  central : J → H
  virRoot : J → V

open ZverykC48 ZverykC48.EnhancedCartanData

abbrev ZverykC48.EnhancedCartanData.matrix {I J H V : Type u} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] (F : EnhancedCartanData I J H V) (i k : I) : ℂ :=
  F.pairing (F.coroot i) (F.root k)

def ZverykC48.EnhancedCartanData.PositiveReal (z : ℂ) : Prop := ∃ r : ℝ, 0 < r ∧ z = (r : ℂ)

def ZverykC48.EnhancedCartanData.NonpositiveInteger (z : ℂ) : Prop := ∃ k : ℤ, k ≤ 0 ∧ z = (k : ℂ)

def ZverykC48.EnhancedCartanData.FiniteDecompositions {A V : Type u} [AddCommGroup V] [Module ℂ V]
    (r : A → V) : Prop :=
  ∀ v : V, Set.Finite {m : A →₀ ℕ | (m.sum fun a n => (n : ℂ) • r a) = v}

def ZverykC48.EnhancedCartanData.simpleRoot {I J H V : Type u} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] (F : EnhancedCartanData I J H V) :
    I ⊕ (J × ℕ+) → V
  | .inl i => F.root i
  | .inr (j, n) => (n.val : ℂ) • F.virRoot j

def ZverykC48.EnhancedCartanData.GeneralizedCartan {I J H V : Type u} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] (F : EnhancedCartanData I J H V) : Prop :=
  Submodule.span ℂ (Set.range F.coroot) = ⊤ ∧
  (∀ i k : I, i ≠ k → PositiveReal (F.matrix i i) →
    NonpositiveInteger (2 * F.matrix i k / F.matrix i i)) ∧
  (∀ i k : I, F.matrix i k = 0 ↔ F.matrix k i = 0) ∧
  FiniteDecompositions F.root

def ZverykC48.EnhancedCartanData.IsEnhanced {I J H V : Type u} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] (F : EnhancedCartanData I J H V) : Prop :=
  F.GeneralizedCartan ∧
  (∀ j : J, F.pairing (F.central j) (F.virRoot j) = 0 ∧
    F.pairing (F.degree j) (F.virRoot j) = -1) ∧
  (∀ (i : I) (j : J), PositiveReal (F.matrix i i) →
    NonpositiveInteger (F.pairing (F.coroot i) (F.virRoot j))) ∧
  FiniteDecompositions F.simpleRoot ∧
  (∀ (i : I) (j : J), F.pairing (F.central j) (F.root i) = 0 ↔
    F.pairing (F.coroot i) (F.virRoot j) = 0) ∧
  (∀ j k : J, F.pairing (F.central j) (F.virRoot k) = 0 ↔
    F.pairing (F.central k) (F.virRoot j) = 0) ∧
  (∀ (i : I) (j : J), F.pairing (F.central j) (F.root i) = 0 →
    F.pairing (F.degree j) (F.root i) = 0) ∧
  (∀ j k : J, k ≠ j → F.pairing (F.central j) (F.virRoot k) = 0 →
    F.pairing (F.degree j) (F.virRoot k) = 0)

def ZverykC48.EnhancedCartanData.Symmetrizable {I J H V : Type u} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] (F : EnhancedCartanData I J H V) : Prop :=
  ∃ (T : H ≃ₗ[ℂ] H) (a : I → ℂ) (b c : J → ℂ),
    (∀ i : I, a i ≠ 0 ∧ T (F.coroot i) = a i • F.coroot i) ∧
    (∀ j : J, b j ≠ 0 ∧ T (F.degree j) = b j • F.degree j) ∧
    (∀ j : J, c j ≠ 0 ∧ T (F.central j) = c j • F.central j) ∧
    (∀ i k : I, F.pairing (T (F.coroot i)) (F.root k) =
      F.pairing (T (F.coroot k)) (F.root i)) ∧
    (∀ (i : I) (j : J), F.pairing (T (F.central j)) (F.root i) =
      F.pairing (T (F.coroot i)) (F.virRoot j)) ∧
    (∀ j k : J, F.pairing (T (F.central j)) (F.virRoot k) =
      F.pairing (T (F.central k)) (F.virRoot j))

def ZverykC48.EnhancedCartanData.Condition43 {I J H V : Type u} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] (F : EnhancedCartanData I J H V) : Prop :=
  (∀ (i : I) (j : J), F.pairing (F.central j) (F.root i) = 0 ↔
    F.pairing (F.degree j) (F.root i) = 0) ∧
  (∀ j k : J, k ≠ j → (F.pairing (F.central j) (F.virRoot k) = 0 ↔
    F.pairing (F.degree j) (F.virRoot k) = 0))

noncomputable def ZverykC48.EnhancedCartanData.deform {I J H V : Type u} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] (F : EnhancedCartanData I J H V) (s t : ℂ) :
    EnhancedCartanData I J H V :=
  { F with degree := fun j => F.degree j + ((1 / 2 : ℂ) * (t / s)^2) • F.central j }

def ZverykC48.EnhancedCartanData.heisenberg {I J H V : Type u} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] (F : EnhancedCartanData I J H V) :
    EnhancedCartanData (I ⊕ (J × ℕ+)) PEmpty H V where
  pairing := F.pairing
  coroot := fun z => match z with
    | .inl i => F.coroot i
    | .inr (j, n) => (n.val : ℂ) • F.central j
  root := F.simpleRoot
  degree := PEmpty.elim
  central := PEmpty.elim
  virRoot := PEmpty.elim

noncomputable def ZverykC48.EnhancedCartanData.h {I J H : Type u} (z : H) : (FreeLieAlgebra ℂ (H ⊕ (I ⊕ (I ⊕ (J × ℤ))))) :=
  FreeLieAlgebra.of ℂ (.inl z)
noncomputable def ZverykC48.EnhancedCartanData.e {I J H : Type u} (i : I) : (FreeLieAlgebra ℂ (H ⊕ (I ⊕ (I ⊕ (J × ℤ))))) :=
  FreeLieAlgebra.of ℂ (.inr (.inl i))
noncomputable def ZverykC48.EnhancedCartanData.f {I J H : Type u} (i : I) : (FreeLieAlgebra ℂ (H ⊕ (I ⊕ (I ⊕ (J × ℤ))))) :=
  FreeLieAlgebra.of ℂ (.inr (.inr (.inl i)))
noncomputable def ZverykC48.EnhancedCartanData.L {I J H : Type u} (j : J) (n : ℤ) : (FreeLieAlgebra ℂ (H ⊕ (I ⊕ (I ⊕ (J × ℤ))))) :=
  FreeLieAlgebra.of ℂ (.inr (.inr (.inr (j, n))))

noncomputable def ZverykC48.EnhancedCartanData.presentationRelations {I J H V : Type u} [AddCommGroup H]
    [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    (F : EnhancedCartanData I J H V) : Set ((FreeLieAlgebra ℂ (H ⊕ (I ⊕ (I ⊕ (J × ℤ)))))) :=
  {z | (∃ a b : H, z = h (a + b) - h a - h b) ∨
    (∃ (a : H) (c : ℂ), z = h (c • a) - c • h a) ∨
    (∃ a b : H, z = ⁅(h a : (FreeLieAlgebra ℂ (H ⊕ (I ⊕ (I ⊕ (J × ℤ)))))), h b⁆) ∨
    (∃ (a : H) (i : I), z = ⁅(h a : (FreeLieAlgebra ℂ (H ⊕ (I ⊕ (I ⊕ (J × ℤ)))))), e i⁆ - F.pairing a (F.root i) • e i) ∨
    (∃ (a : H) (i : I), z = ⁅(h a : (FreeLieAlgebra ℂ (H ⊕ (I ⊕ (I ⊕ (J × ℤ)))))), f i⁆ + F.pairing a (F.root i) • f i) ∨
    (∃ i k : I, z = ⁅(e i : (FreeLieAlgebra ℂ (H ⊕ (I ⊕ (I ⊕ (J × ℤ)))))), f k⁆ - (if i = k then h (F.coroot i) else 0)) ∨
    (∃ (a : H) (j : J) (n : ℤ),
      z = ⁅(h a : (FreeLieAlgebra ℂ (H ⊕ (I ⊕ (I ⊕ (J × ℤ)))))), L j n⁆ - ((n : ℂ) * F.pairing a (F.virRoot j)) • L j n) ∨
    (∃ (j : J) (n m : ℤ), z = ⁅(L j n : (FreeLieAlgebra ℂ (H ⊕ (I ⊕ (I ⊕ (J × ℤ)))))), L j m⁆ - ((n - m : ℤ) : ℂ) • L j (n + m) -
      (if n = -m then ((n^3 - n : ℤ) : ℂ) • h (F.central j) else 0)) ∨
    (∃ j : J, z = L j 0 - h (F.degree j)) ∨
    (∃ (j k : J) (n m : ℤ), j ≠ k ∧ n * m < 0 ∧ z = ⁅(L j n : (FreeLieAlgebra ℂ (H ⊕ (I ⊕ (I ⊕ (J × ℤ)))))), L k m⁆) ∨
    (∃ (i : I) (j : J) (n : ℤ), n < 0 ∧ z = ⁅(e i : (FreeLieAlgebra ℂ (H ⊕ (I ⊕ (I ⊕ (J × ℤ)))))), L j n⁆) ∨
    (∃ (i : I) (j : J) (n : ℤ), 0 < n ∧ z = ⁅(f i : (FreeLieAlgebra ℂ (H ⊕ (I ⊕ (I ⊕ (J × ℤ)))))), L j n⁆)}

noncomputable def ZverykC48.EnhancedCartanData.presentationIdeal {I J H V : Type u} [AddCommGroup H]
    [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    (F : EnhancedCartanData I J H V) : LieIdeal ℂ ((FreeLieAlgebra ℂ (H ⊕ (I ⊕ (I ⊕ (J × ℤ)))))) :=
  LieSubmodule.lieSpan ℂ ((FreeLieAlgebra ℂ (H ⊕ (I ⊕ (I ⊕ (J × ℤ)))))) (presentationRelations F)

abbrev ZverykC48.EnhancedCartanData.Presented {I J H V : Type u} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] (F : EnhancedCartanData I J H V) :=
  (FreeLieAlgebra ℂ (H ⊕ (I ⊕ (I ⊕ (J × ℤ))))) ⧸ presentationIdeal F

noncomputable def ZverykC48.EnhancedCartanData.ph {I J H V : Type u} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] (F : EnhancedCartanData I J H V) (a : H) : Presented F :=
  Submodule.Quotient.mk (h a)
noncomputable def ZverykC48.EnhancedCartanData.pe {I J H V : Type u} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] (F : EnhancedCartanData I J H V) (i : I) : Presented F :=
  Submodule.Quotient.mk (e i)
noncomputable def ZverykC48.EnhancedCartanData.pf {I J H V : Type u} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] (F : EnhancedCartanData I J H V) (i : I) : Presented F :=
  Submodule.Quotient.mk (f i)
noncomputable def ZverykC48.EnhancedCartanData.pL {I J H V : Type u} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] (F : EnhancedCartanData I J H V) (j : J) (n : ℤ) : Presented F :=
  Submodule.Quotient.mk (L j n)

noncomputable def ZverykC48.EnhancedCartanData.cyclic {A : Type u} [LieRing A] [LieAlgebra ℂ A]
    (S : Set A) (w : A) : Submodule ℂ A :=
  (LieSubmodule.lieSpan ℂ (LieSubalgebra.lieSpan ℂ A S) ({w} : Set A)).toSubmodule

def ZverykC48.EnhancedCartanData.HighestProper {A : Type u} [LieRing A] [LieAlgebra ℂ A]
    (S T D : Set A) (w x : A) : Prop :=
  x ≠ 0 ∧ x ∈ cyclic S w ∧ (∀ y ∈ T, ⁅y, x⁆ = 0) ∧
    (∀ y ∈ D, ∃ a : ℂ, ⁅y, x⁆ = a • x) ∧ cyclic S x < cyclic S w

noncomputable def ZverykC48.EnhancedCartanData.rankOne {I J H V : Type u} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] (F : EnhancedCartanData I J H V) (i : I) : Set (Presented F) :=
  {pe F i, pf F i, ph F (F.coroot i)}
noncomputable def ZverykC48.EnhancedCartanData.virasoro {I J H V : Type u} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] (F : EnhancedCartanData I J H V) (j : J) : Set (Presented F) :=
  Set.range (pL F j) ∪ {ph F (F.central j)}

noncomputable def ZverykC48.EnhancedCartanData.sideSeed {I J H V : Type u} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] (F : EnhancedCartanData I J H V)
    (side : Bool) (i : I) : Presented F := if side then pe F i else pf F i

noncomputable def ZverykC48.EnhancedCartanData.modeSign (side : Bool) : ℤ := if side then 1 else -1

noncomputable def ZverykC48.EnhancedCartanData.localRelations {I J H V : Type u} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] (F : EnhancedCartanData I J H V) : Set (Presented F) :=
  {x | ∃ side : Bool,
    (∃ i k : I, i ≠ k ∧ HighestProper (rankOne F i) {sideSeed F (!side) i} {ph F (F.coroot i)}
      (sideSeed F side k) x) ∨
    (∃ (i : I) (j : J) (n : ℤ), 0 < n ∧
      HighestProper (rankOne F i) {sideSeed F (!side) i} {ph F (F.coroot i)}
        (pL F j (modeSign side * n)) x) ∨
    (∃ (i : I) (j : J), F.pairing (F.central j) (F.root i) = 0 ∧
      F.pairing (F.degree j) (F.root i) = 0 ∧
      (HighestProper (virasoro F j) {y | ∃ n : ℤ, 0 < n ∧ y = pL F j (-modeSign side * n)}
        {ph F (F.degree j), ph F (F.central j)} (sideSeed F side i) x ∨
       ∃ m : ℤ, 0 < m ∧ x = ⁅pL F j (modeSign side * m), sideSeed F side i⁆)) ∨
    (∃ (j k : J) (n : ℤ), j ≠ k ∧ 0 < n ∧
      F.pairing (F.central j) (F.virRoot k) = 0 ∧
      F.pairing (F.degree j) (F.virRoot k) = 0 ∧
      (HighestProper (virasoro F j) {y | ∃ m : ℤ, 0 < m ∧ y = pL F j (-modeSign side * m)}
        {ph F (F.degree j), ph F (F.central j)} (pL F k (modeSign side * n)) x ∨
       ∃ m : ℤ, 0 < m ∧ x = ⁅pL F j (modeSign side * m), pL F k (modeSign side * n)⁆))}

noncomputable def ZverykC48.EnhancedCartanData.localIdeal {I J H V : Type u} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] (F : EnhancedCartanData I J H V) : LieIdeal ℂ (Presented F) :=
  LieSubmodule.lieSpan ℂ (Presented F) (localRelations F)

abbrev ZverykC48.EnhancedCartanData.VBKM {I J H V : Type u} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] (F : EnhancedCartanData I J H V) :=
  Presented F ⧸ localIdeal F

noncomputable def ZverykC48.EnhancedCartanData.cartanSubspace {I J H V : Type u} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] (F : EnhancedCartanData I J H V) : Submodule ℂ (VBKM F) :=
  Submodule.span ℂ (Set.range (fun a : H =>
    (Submodule.Quotient.mk (ph F a) : VBKM F)))

def ZverykC48.EnhancedCartanData.IdealRigidity {I J H V : Type u} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] (F : EnhancedCartanData I J H V) : Prop :=
  ∀ K : LieIdeal ℂ (VBKM F), K.toSubmodule ⊓ cartanSubspace F = ⊥ → K = ⊥

/-- Conjecture 4.8 in Zveryk, arXiv:2609.15729v2, p. 18. -/
def wishpool_target_prop : Prop :=
  ∀ (I J H V : Type) [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    (F : EnhancedCartanData I J H V),
    F.IsEnhanced → F.Symmetrizable →
    ∀ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) →
      (if s = 0 then (F.heisenberg).IdealRigidity
       else (F.deform s t).Condition43 → (F.deform s t).IdealRigidity)
