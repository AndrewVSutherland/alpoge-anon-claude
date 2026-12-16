import P.PureShimuraVarieties.SymplecticEmbeddings.DerivedSeriesToEnd
import P.SpecialClosureComplexity.Eigenspaces.IsNilpotentNegMemIff
import P.SpecialClosureComplexity.Eigenspaces.BaseSupportEquivBaseSupp

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl.W
open Matrix Module PureShimura.L
open Lie (Sub)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {L : LieLattice n} {K F ι : Type} [Field K] [Field F] [Fintype ι] {O : ValuationSubring K}

section
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
theorem algebraMapIdentity_2 (x : MatrixMvPolynomialCondition n R) : (ad L R x).map f = ad L S (f ∘ x) := Matrix.ext fun i j => by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast,
    Function.comp_apply]
theorem mapMatrixIdentity (A : Matrix ι ι R) (x : ι → R) : f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) := funext (f.map_mulVec A x)
theorem colIdentityEqAlgebraMap (x y : MatrixMvPolynomialCondition n R) : f ∘ (ad L R x *ᵥ y) = ad L S (f ∘ x) *ᵥ (f ∘ y) := by rw [mapMatrixIdentity, algebraMapIdentity_2]
theorem traceIdentity_8 (A B : Matrix ι ι R) : f (A * B).trace = (A.map f * B.map f).trace := by
  rw [← Matrix.map_mul, AddMonoidHom.map_trace f]
theorem mapMatrixIdentity_6 (x y : MatrixMvPolynomialCondition n R) : f (x ⬝ᵥ isKillingDistinct L R *ᵥ y) = (f ∘ x) ⬝ᵥ isKillingDistinct L S *ᵥ (f ∘ y) := by
  rw [traceIdentity, traceIdentity, traceIdentity_8, algebraMapIdentity_2, algebraMapIdentity_2]
end

def G (_ : LieLattice n) (K : Type) := MatrixMvPolynomialCondition n K
instance [CharZero K] : LieRing (G L K) := LT.mulMemToSubmodule L K
instance [CharZero K] : LieAlgebra K (G L K) := LT.la L K
instance [CharZero K] : FiniteDimensional K (G L K) := inferInstanceAs (FiniteDimensional K (MatrixMvPolynomialCondition n K))
def constantCoeffEqAdd [CharZero K] {V : subringInProof_5 n K} (h : Sub L V) : LieSubalgebra K (G L K) := ⟨V, fun a b => h _ a _ b⟩
variable (L) in
def submoduleSubgroup_2 (V : subringInProof_5 n K) : Prop := Sub L V ∧ ∀ x ∈ V, (∀ y ∈ V, ad L K x *ᵥ ad L K x *ᵥ y = 0) → x = 0
section
variable [CharZero K] {V : subringInProof_5 n K}
theorem submoduleSubgroup_2.isKillingDistinct (h : submoduleSubgroup_2 L V) : LieAlgebra.IsKilling K (constantCoeffEqAdd h.1) :=
  xEqZero_12.2 fun x a => Subtype.ext (h.2 _ x.2 fun y m => congrArg Subtype.val (a ⟨y, m⟩))
theorem submoduleSubgroup_5 (s : Sub L V) (h : LieAlgebra.IsKilling K (constantCoeffEqAdd s)) : submoduleSubgroup_2 L V :=
  ⟨s, fun x m a => congrArg Subtype.val (xEqZero_12.1 h ⟨x, m⟩ fun y => Subtype.ext (a _ y.2))⟩
theorem submoduleSubgroup_4 (h : SubColIdentityCondition L V) : submoduleSubgroup_2 L V := submoduleSubgroup_5 h.1 <|
  have := (LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals K (constantCoeffEqAdd h.1)).2 fun I _ => eq_bot_iff.2 fun x k => Subtype.ext
    ((h.2 (I.toSubmodule.map V.subtype) (V.map_subtype_le _) (by
      rintro a m _ ⟨b, p, rfl⟩; exact ⟨_, I.lie_mem (x := ⟨a, m⟩) p, rfl⟩) (by
      rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
      exact congrArg (·.1.1) (trivial_lie_zero I I ⟨a, p⟩ ⟨b, q⟩))).le ⟨x, k, rfl⟩)
  inferInstance
theorem submoduleSubgroup_2.mulEqCard (h : submoduleSubgroup_2 L V) {M : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M] (ρ : MatrixMvPolynomialCondition n K →ₗ[K] End K M)
    (r : ∀ x ∈ V, ∀ y ∈ V, ρ (ad L K x *ᵥ y) = ρ x * ρ y - ρ y * ρ x) {P Q : Submodule K M} (l : Q ≤ P)
    (s : ∀ x ∈ V, ∀ w ∈ P, ρ x w ∈ Q) {m : M} (a : m ∈ P) : ∃ z, (∀ x ∈ V, ρ x z = 0) ∧ m - z ∈ Q :=
  have := h.isKillingDistinct
  (subMemQ (L := constantCoeffEqAdd h.1) ⟨ρ ∘ₗ V.subtype, fun {x y} => r _ x.2 _ y.2⟩ l (fun x => s _ x.2) a).imp fun _ b =>
    ⟨fun x m => b.1 ⟨x, m⟩, b.2⟩
theorem submoduleSubgroup_2.subMemQ_2 (h : submoduleSubgroup_2 L V) {P Q : subringInProof_5 n K} (l : Q ≤ P) (s : ∀ x ∈ V, ∀ w ∈ P, ad L K x *ᵥ w ∈ Q) {m} (a : m ∈ P) :
    ∃ z, (∀ x ∈ V, ad L K x *ᵥ z = 0) ∧ m - z ∈ Q :=
  h.mulEqCard (toLinAlgEquiv'.toLinearMap ∘ₗ matrixInProof_14 L K) (fun x _ y _ => (congrArg toLinAlgEquiv' (mulIdentity_3 x y)).trans (by
    rw [map_sub, map_mul, map_mul]; rfl)) l s a
theorem submoduleSubgroup_2.perfectFieldResidueField (h : submoduleSubgroup_2 L V) {Q : subringInProof_5 n K} (s : ∀ x ∈ V, ∀ w ∈ V, ad L K x *ᵥ w ∈ Q) : V ≤ Q := fun x m => by
  obtain ⟨z, a, b⟩ := h.subMemQ_2 (inf_le_left (b := Q)) (fun x p w q => ⟨h.1 x p w q, s x p w q⟩) m
  rw [h.2 z (by simpa using sub_mem m b.1) fun y p => by rw [mulVecDotProductEq z y, a y p, neg_zero, mulVec_zero], sub_zero] at b
  exact b.2
end

theorem monicEqAlgebraMap {x : ι → K} (h : x ≠ 0) : ∃ i, x i ≠ 0 ∧ ∀ j, (x i)⁻¹ * x j ∈ O := by
  obtain ⟨k, a⟩ := Function.ne_iff.1 h
  obtain ⟨i, -, b⟩ := Finset.exists_max_image .univ (fun i => O.valuation (x i)) ⟨k, Finset.mem_univ k⟩
  have p := ((Valuation.pos_iff _).2 a).trans_le (b k (Finset.mem_univ k))
  exact ⟨i, (Valuation.pos_iff _).1 p, fun j => (O.valuation_le_one_iff _).1 (by
    rw [map_mul, map_inv₀, inv_mul_le_iff₀ p, mul_one]; exact b j (Finset.mem_univ j))⟩

variable (O) in
theorem inrBound {M : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M] (c : M →ₗ[K] ι → K) (i : ∀ x, c x = 0 → x = 0)
    (V : Submodule K M) : ∃ e : ι → M, (∀ p, e p ∈ V ∧ ∀ j, c (e p) j ∈ O) ∧ ∀ w ∈ V, w = ∑ q, c w q • e q := by
  classical
  induction hd : finrank K V using Nat.strong_induction_on generalizing V with | _ d ih =>
  obtain rfl | ⟨y, m, y0Impl⟩ := (eq_or_ne V ⊥).imp_right (Submodule.exists_mem_ne_zero_of_ne_bot ·)
  · exact ⟨0, by simp, by simp⟩
  obtain ⟨k, a, b⟩ := monicEqAlgebraMap (O := O) (mt (i y) y0Impl)
  obtain ⟨x, m, a, b⟩ : ∃ x ∈ V, c x k = 1 ∧ ∀ j, c x j ∈ O :=
    ⟨(c y k)⁻¹ • y, V.smul_mem _ m, by simp [a], by simpa using b⟩
  obtain ⟨e, e1, e2⟩ := ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 fun l => one_ne_zero
    (a.symm.trans (l m)))) (V ⊓ LinearMap.ker (.proj k ∘ₗ c)) rfl
  refine ⟨e + Pi.single k (x - ∑ q, c x q • e q), fun p => ?_, fun w v => ?_⟩
  · rw [Pi.add_apply, Pi.single_apply]
    split_ifs
    · refine ⟨add_mem (e1 p).1.1 (sub_mem m (sum_mem fun q _ => V.smul_mem _ (e1 q).1.1)), fun j => ?_⟩
      simp only [map_add, map_sub, map_sum, map_smul, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
      exact add_mem ((e1 p).2 j) (sub_mem (b j) (sum_mem fun q _ => mul_mem (b q) ((e1 q).2 j)))
    · exact (add_zero (e p)).symm ▸ ⟨(e1 p).1.1, (e1 p).2⟩
  · have := e2 (w - c w k • x) ⟨sub_mem v (V.smul_mem _ m), by simp [a]⟩
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, sub_smul, smul_assoc, Finset.sum_sub_distrib,
      ← Finset.smul_sum] at this
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, smul_sub]
    exact (sub_eq_iff_eq_add.1 this).trans (by abel)

variable (φ : O →+* F) (hs : Function.Surjective φ)
include hs
theorem valuationIff_21 {a : O} : φ a = 0 ↔ O.valuation a < 1 :=
  (SetLike.ext_iff.1 (IsLocalRing.ker_eq_maximalIdeal φ hs) a).trans (O.valuation_lt_one_iff a)
theorem nontrivialTensorProduct [IsAlgClosed K] : IsAlgClosed F := IsAlgClosed.of_exists_root F fun p m i => by
  obtain ⟨q, rfl, d, m'⟩ := Polynomial.lifts_and_degree_eq_and_monic (Polynomial.map_surjective φ hs p) m
  obtain ⟨x, h⟩ := IsAlgClosed.exists_aeval_eq_zero K q (d ▸ (Polynomial.degree_pos_of_irreducible i).ne')
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ⟨q, m', h⟩
  rw [Polynomial.aeval_algebraMap_apply, map_eq_zero_iff _ Subtype.val_injective] at h
  exact ⟨φ y, (Polynomial.eval_map_apply φ y).trans ((congrArg φ h).trans (map_zero φ))⟩
omit [Fintype ι] in
def polynomialIdentity (V : Submodule K (ι → K)) : Submodule F (ι → F) where
  carrier := {x | ∃ b : ι → O, O.subtype ∘ b ∈ V ∧ φ ∘ b = x}
  add_mem' := fun ⟨a, p, q⟩ ⟨b, r, s⟩ => ⟨a + b, add_mem p r, q ▸ s ▸ funext fun _ => map_add φ _ _⟩
  zero_mem' := ⟨0, zero_mem V, funext fun _ => map_zero φ⟩
  smul_mem' := fun c _ ⟨a, p, q⟩ => (hs c).elim fun t e => ⟨t • a, V.smul_mem t.1 p, e ▸ q ▸ funext fun _ => map_mul φ _ _⟩
def lieSubalgebraMatrix [DecidableEq ι] (B : LieSubalgebra K (Matrix ι ι K)) : LieSubalgebra F (Matrix ι ι F) where
  carrier := {x | ∃ b : Matrix ι ι O, O.subtype.mapMatrix b ∈ B ∧ φ.mapMatrix b = x}
  add_mem' := fun ⟨a, p, q⟩ ⟨b, r, s⟩ => ⟨a + b, add_mem p r, q ▸ s ▸ map_add _ _ _⟩
  zero_mem' := ⟨0, zero_mem B, map_zero _⟩
  smul_mem' := fun c _ ⟨a, p, q⟩ => (hs c).elim fun t e =>
    ⟨t • a, B.smul_mem t.1 p, e ▸ q ▸ Matrix.ext fun _ _ => map_mul φ _ _⟩
  lie_mem' := fun ⟨a, p, q⟩ ⟨b, r, s⟩ => ⟨a * b - b * a, by rw [map_sub, map_mul, map_mul]; exact B.lie_mem p r, by
    rw [map_sub, map_mul, map_mul, q, s]; rfl⟩
variable {φ hs}
theorem polynomialIdentityMembership {A B C : subringInProof_5 n K} (h : ∀ a ∈ A, ∀ b ∈ B, ad L K a *ᵥ b ∈ C) :
    ∀ a ∈ polynomialIdentity φ hs A, ∀ b ∈ polynomialIdentity φ hs B, ad L F a *ᵥ b ∈ polynomialIdentity φ hs C := by
  rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
  exact ⟨_, colIdentityEqAlgebraMap O.subtype a b ▸ h _ p _ q, colIdentityEqAlgebraMap φ a b⟩
omit hs in
theorem polynomialIdentityEqZero {a b : MatrixMvPolynomialCondition n O} (h : ad L K (O.subtype ∘ a) *ᵥ (O.subtype ∘ b) = 0) : ad L F (φ ∘ a) *ᵥ (φ ∘ b) = 0 := by
  rw [← colIdentityEqAlgebraMap] at h ⊢
  exact funext fun i => (congrArg φ (Subtype.ext (congrFun h i))).trans (map_zero φ)
theorem submonoidInProof_22 {V : subringInProof_5 n K} (h : ∀ x ∈ polynomialIdentity φ hs V, (∀ a ∈ polynomialIdentity φ hs V, x ⬝ᵥ isKillingDistinct L F *ᵥ a = 0) → x = 0) : submonoidInProof_5 L O 1 V :=
  fun x m a j => by_contra fun d => by
    rw [one_smul] at d
    obtain ⟨i, p, q⟩ := monicEqAlgebraMap (O := O) (x := x) fun z => d (z ▸ zero_mem O)
    have := h _ ⟨fun j => ⟨_, q j⟩, V.smul_mem _ m, rfl⟩ (by
      rintro _ ⟨b, r, rfl⟩
      rw [← mapMatrixIdentity_6, valuationIff_21 φ hs, show ((_ : O) : K) = _ from (mapMatrixIdentity_6 O.subtype (fun j => ⟨_, q j⟩) b).trans
        (smul_dotProduct (x i)⁻¹ x _), smul_eq_mul, map_mul, map_inv₀]
      exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (a _ r fun k => (b k).2))).trans_lt
        (inv_lt_one_of_one_lt₀ (not_le.1 fun l => d (mul_inv_cancel_left₀ p (x j) ▸
          mul_mem ((O.valuation_le_one_iff _).1 l) (q j)))))
    exact ((valuationIff_21 φ hs).1 (congrFun this i)).ne (by simp [p])

variable [CharZero K] [CharZero F]
theorem lieAlgebraIsKilling_2 [IsAlgClosed K] [DecidableEq ι] {t : K} (ht : t ∉ O) (B : LieSubalgebra K (Matrix ι ι K))
    (pf : ∀ Q : Submodule K (Matrix ι ι K), (∀ a ∈ B, ∀ b ∈ B, a * b - b * a ∈ Q) → ∀ a ∈ B, a ∈ Q)
    (u : ∀ x ∈ B, (∀ a ∈ B, DiagonalMvPolynomialCondition O a → (x * a).trace ∈ O) → DiagonalMvPolynomialCondition O x) : LieAlgebra.IsKilling F (lieSubalgebraMatrix φ hs B) := by
  have := nontrivialTensorProduct φ hs
  obtain ⟨e, e1, e2⟩ := inrBound O (ι := ι × ι) (LinearMap.pi fun p => entryLinearMap K K p.1 p.2)
    (fun _ h => Matrix.ext fun i j => congrFun h (i, j)) B.toSubmodule
  obtain ⟨e, rfl⟩ : ∃ e' : ι × ι → Matrix ι ι O, e = fun p => O.subtype.mapMatrix (e' p) :=
    ⟨fun p => of fun i j => ⟨_, (e1 p).2 (i, j)⟩, rfl⟩
  have nd : ∀ x : lieSubalgebraMatrix φ hs B, (∀ y : lieSubalgebraMatrix φ hs B, (x.1 * y.1).trace = 0) → x = 0 := by
    rintro ⟨_, b, m, rfl⟩ a
    have t1 : O.valuation t⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (O.valuation_le_one_iff _).1 ht))
    obtain ⟨i, p, q⟩ := monicEqAlgebraMap (O := O) (x := fun o : Option (ι × ι) => o.elim t⁻¹ fun p => (b * e p).trace)
      fun z => ht (inv_eq_zero.1 (congrFun z none) ▸ zero_mem O)
    have := u _ (B.smul_mem _ m) fun c r s => by
      rw [e2 c r, Finset.mul_sum, trace_sum]
      refine sum_mem fun k _ => ?_
      rw [mul_smul_comm, trace_smul, smul_mul_assoc, trace_smul]
      exact mul_mem (s _ _) ((congrArg (_ * · ∈ O) (traceIdentity_8 O.subtype b (e k))).mp (q (some k)))
    refine Subtype.ext (Matrix.ext fun j k => (valuationIff_21 φ hs).2 ?_)
    rw [← mul_inv_cancel_left₀ p (b j k : K), map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (this j k))).trans_lt (i.casesOn t1 fun p =>
      (valuationIff_21 φ hs).1 ((traceIdentity_8 φ _ _).trans (a ⟨_, e p, (e1 p).1, rfl⟩)))
  refine isKillingInProof_4 (lieSubalgebraMatrix φ hs B).incl nd fun x a => nd x fun y => (isNilpotent_trace_of_isNilpotent
    (Commute.isNilpotent_mul_right (sub_eq_zero.1 (congrArg Subtype.val (a y))).symm ?_)).eq_zero
  obtain ⟨_, b, m, rfl⟩ := x
  have sp : ∀ a ∈ B, a ∈ Submodule.span K (Set.range fun p => O.subtype.mapMatrix (e p)) := fun a m =>
    e2 a m ▸ sum_mem fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
  refine ThetaFunctions.N.isNilpotentInProof_8 O.subtype Subtype.val_injective φ b fun μ h => ?_
  have := ThetaFunctions.N.valuationLtOne_54 O (fun k mvPolynomialInProof => (O.valuation_le_one (k : O)).eq_of_not_lt fun l => Nat.cast_ne_zero.2 mvPolynomialInProof
    ((map_natCast φ k).symm.trans ((valuationIff_21 φ hs).2 l))) (fun p => e2 _ (e1 p).1) (fun p => sp _ (B.lie_mem (e1 p).1 m))
    (fun p i j => by
      rw [show _ - _ = O.subtype.mapMatrix (e p * b - b * e p) by rw [map_sub, map_mul, map_mul]]
      refine (valuationIff_21 φ hs).1 (congrFun₂ (show φ.mapMatrix _ = 0 from ?_) i j)
      rw [map_sub, map_mul, map_mul]
      exact congrArg Subtype.val (a ⟨_, e p, (e1 p).1, rfl⟩))
    (pf _ (fun a p b q => ThetaFunctions.N.mulMemW (by
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩; exact Submodule.subset_span ⟨(p, q), rfl⟩) (sp a p) (sp b q)) _ m) h
  exact ⟨⟨μ, (O.valuation_le_one_iff _).1 this.le⟩, rfl, (valuationIff_21 φ hs).2 this⟩

omit [CharZero K] in
theorem lift {V : subringInProof_5 n K} (s : Sub L V) (h : submoduleSubgroup_2 L (polynomialIdentity φ hs V)) {z : MatrixMvPolynomialCondition n F} (a : ∀ x ∈ polynomialIdentity φ hs V, ad L F x *ᵥ z = 0) :
    ∃ c : MatrixMvPolynomialCondition n O, φ ∘ c = z ∧ ∀ x ∈ V, ad L K x *ᵥ (O.subtype ∘ c) = 0 := by
  obtain ⟨e, e1, e2⟩ := inrBound O LinearMap.id (fun _ h => h) V
  obtain ⟨e, rfl⟩ : ∃ e' : Fin n → MatrixMvPolynomialCondition n O, e = fun p => O.subtype ∘ e' p := ⟨fun p i => ⟨_, (e1 p).2 i⟩, rfl⟩
  let d : MatrixMvPolynomialCondition n K →ₗ[K] Fin n × Fin n → K := .pi fun p => .proj p.1 ∘ₗ (ad L K (O.subtype ∘ e p.2)).mulVecLin
  have d1 : ∀ x ∈ V, ∀ m, ad L K x *ᵥ m = of (d m).curry *ᵥ x := fun x p m => by
    conv_lhs => rw [e2 x p, sumIdentity_2, sum_mulVec]
    exact funext fun i => (Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun q _ => by
      rw [matrixMapSmulEq, smul_mulVec]; exact mul_comm _ _)
  obtain ⟨σ, s1, s2⟩ := inrBound O LinearMap.id (fun _ h => h) (LinearMap.range d)
  let D := d.restrictScalars O ∘ₗ (Algebra.linearMap O K).compLeft (Fin n)
  have D1 : ∀ m p, D m p = (ad L O (e p.2) *ᵥ m) p.1 := fun m p => (congrFun (colIdentityEqAlgebraMap O.subtype _ m) p.1).symm
  choose m hm using fun q => Submodule.le_of_le_smul_of_le_jacobson_bot (N := LinearMap.range D)
    (Submodule.fg_span (Set.finite_range σ)) (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun q => by
      obtain ⟨⟨m, r⟩, i⟩ := s1 q
      obtain ⟨C, hC⟩ : ∃ C : FlipCondition n O, C.map O.subtype = of (d m).curry := ⟨of fun a b => ⟨_, (r ▸ i) (a, b)⟩, rfl⟩
      have c1 : ∀ a, O.subtype ∘ a ∈ V → O.subtype ∘ (C *ᵥ a) = ad L K (O.subtype ∘ a) *ᵥ m := fun a p => by
        rw [mapMatrixIdentity, hC, d1 _ p]
      obtain ⟨⟨z, t⟩, z1Impl, z2Impl⟩ := h.mulEqCard (M := MatrixMvPolynomialCondition n F × F) (LinearMap.mk₂ F (fun x v => (ad L F x *ᵥ v.1 + v.2 • C.map φ *ᵥ x, 0))
        (fun _ _ _ => by simp [addIdentity_2, add_mulVec, mulVec_add, add_add_add_comm])
        (fun c _ v => by simp [matrixMapSmulEq, smul_mulVec, mulVec_smul, smul_comm c v.2])
        (fun _ _ _ => by simp [mulVec_add, add_smul, add_add_add_comm]) fun _ _ _ => by simp [mulVec_smul, mul_smul]) (by
          rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
          have : C *ᵥ ad L O a *ᵥ b + ad L O b *ᵥ C *ᵥ a = ad L O a *ᵥ C *ᵥ b := Subtype.val_injective.comp_left (show
              O.subtype ∘ _ + O.subtype ∘ _ = O.subtype ∘ _ by
            rw [c1 _ (colIdentityEqAlgebraMap O.subtype a b ▸ s _ p _ q), colIdentityEqAlgebraMap, colIdentityEqAlgebraMap, colIdentityEqAlgebraMap, c1 a p, c1 b q, ← arithmeticEqMvPolynomial])
          replace this : φ ∘ _ + φ ∘ _ = φ ∘ _ := funext fun i => (map_add φ _ _).symm.trans (congrArg φ (congrFun this i))
          simp only [mapMatrixIdentity, algebraMapIdentity_2] at this
          refine LinearMap.ext fun v => Prod.ext ?_ (sub_self _).symm
          simp only [LinearMap.mk₂_apply, LinearMap.sub_apply, End.mul_apply, Prod.fst_sub, mulVec_add, mulVec_smul, ← this,
            arithmeticEqMvPolynomial (φ ∘ a) (φ ∘ b) v.1]
          module) (Q := LinearMap.ker (.snd F _ F)) le_top (fun _ _ _ _ => rfl) (m := (0, 1)) trivial
      obtain rfl : 1 = t := sub_eq_zero.1 z2Impl
      obtain ⟨z, rfl⟩ := hs.comp_left z
      rw [← neg_add_cancel_left (D z) (σ q), s2 (D z + σ q) (add_mem ⟨_, rfl⟩ (s1 q).1)]
      refine Submodule.add_mem_sup (neg_mem ⟨z, rfl⟩) (sum_mem fun p _ => ?_)
      rw [show LinearMap.id (D z + σ q) p = ((ad L O (e p.2) *ᵥ z + C *ᵥ e p.2) p.1 : O) from congrArg₂ _ (D1 z p)
        ((congrFun r p).symm.trans (congrFun (c1 _ (e1 p.2).1) p.1).symm)]
      refine Submodule.smul_mem_smul ((IsLocalRing.ker_eq_maximalIdeal φ hs).le ((map_add φ _ _).trans (.trans ?_
        (congrFun (congrArg Prod.fst (z1Impl _ ⟨_, (e1 p.2).1, rfl⟩)) p.1)))) (Submodule.subset_span ⟨p, rfl⟩)
      exact congrArg₂ _ (congrFun (colIdentityEqAlgebraMap φ _ _) _) ((congrFun (mapMatrixIdentity φ _ _) _).trans (one_mul _).symm)))
    (Submodule.subset_span ⟨q, rfl⟩)
  obtain ⟨z, rfl⟩ := hs.comp_left z
  refine ⟨z - ∑ p, (ad L O (e p.2) *ᵥ z) p.1 • m p, funext fun i => ?_, fun x p => ?_⟩
  · have : ∀ p : Fin n × Fin n, φ ((ad L O (e p.2) *ᵥ z) p.1) = 0 := fun p =>
      congrFun ((colIdentityEqAlgebraMap φ _ _).trans (a _ ⟨_, (e1 p.2).1, rfl⟩)) p.1
    simp [this]
  · refine (d1 x p _).trans ((congrArg (fun v => of (Function.curry v) *ᵥ x) ((map_sub D z _).trans
      (sub_eq_zero.2 ((s2 (D z) ⟨_, rfl⟩).trans ?_)))).trans (zero_mulVec x))
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul, hm]; exact congrArg (· • σ p) (D1 z p)

end PureShimura.BinaryPolynomialImpl.W
