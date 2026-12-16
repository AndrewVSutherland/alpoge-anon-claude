import P.PureShimuraVarieties.SymplecticEmbeddings.WellFoundedGtMemEigenspaceIff
import P.PureShimuraVarieties.SymplecticEmbeddings.ResidueIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl.W
open Matrix Module PureShimura.L
open Lie (Sub)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {L : LieLattice n} {K F ι : Type} [Field K] [Field F] [Fintype ι] {O : ValuationSubring K}
  {φ : O →+* F} {hs : Function.Surjective φ}

theorem polynomialIdentity_48 {R S : Type} [Ring R] [Ring S] (f : R →+* S) (a : R) (p : Polynomial ℤ) :
    Polynomial.aeval (f a) p = f (Polynomial.aeval a p) := Polynomial.aeval_algHom_apply f.toIntAlgHom a p

theorem traceLeCard {e : Fin n → FlipCondition n K} (he : CompleteOrthogonalIdempotents e) (i : ∀ χ, DiagonalMvPolynomialCondition O (e χ)) {A : FlipCondition n K}
    (a : A ∈ Submodule.span K (Set.range e)) : (∀ c, Zd c A → DiagonalMvPolynomialCondition O A) ∧
      (∀ B ∈ Submodule.span K (Set.range e), A * B = B * A) ∧ ∃ B, B * A * A = A := by
  let ψ := AlgHom.ofLinearMap (Fintype.linearCombination K e) (by simp [Fintype.linearCombination_apply, he.complete])
    fun a b => by simp [Fintype.linearCombination_apply, Finset.sum_mul, Finset.mul_sum, he.mul_eq, smul_smul, mul_comm]
  rw [← Fintype.range_linearCombination] at a ⊢
  obtain ⟨a, rfl : ψ a = A⟩ := a
  refine ⟨fun c z => show ∑ χ, a χ • e χ ∈ O.toSubring.matrix from sum_mem fun χ _ j k => ?_, ?_, ψ a⁻¹, ?_⟩
  · have := map_mul ψ (Polynomial.aeval a (residueIdentity c)) (Pi.single χ 1)
    rw [show ψ (Polynomial.aeval a (residueIdentity c)) = 0 from (Polynomial.aeval_algHom_apply (ψ.restrictScalars ℤ) a _).symm.trans z,
      zero_mul, ← Pi.single_mul_right, mul_one] at this
    refine (smul_eq_zero.1 ((Fintype.linearCombination_apply_single K e _ _).symm.trans this)).elim
      (fun z => O.mul_mem (a χ) _ ?_ (i χ j k)) fun z => by simp [z]
    simp only [map_prod, map_sub, Polynomial.aeval_X, eq_intCast, map_intCast, Finset.prod_apply,
      Finset.prod_eq_zero_iff] at z
    exact z.elim fun l p => (sub_eq_zero.1 p.2).symm ▸ intCast_mem O l
  · rintro _ ⟨b, rfl⟩
    exact (map_mul ψ a b).symm.trans ((congrArg ψ (mul_comm a b)).trans (map_mul ψ b a))
  · rw [← map_mul, ← map_mul]
    exact congrArg ψ (funext fun χ => inv_mul_mul_self (a χ))

theorem subtypeIdentity_2 (d : MatrixMvPolynomialCondition n K →ₗ[K] ι → K) (V : subringInProof_5 n K) (h : ∀ m ∈ V, (∀ i, d m i ∈ O) → ∃ a : MatrixMvPolynomialCondition n O, O.subtype ∘ a ∈ V ∧
    ∀ i, O.valuation (d (m - O.subtype ∘ a) i) < 1) :
    ∃ e : ι → MatrixMvPolynomialCondition n O, (∀ q, O.subtype ∘ e q ∈ V) ∧ ∀ m ∈ V, d m = d (∑ q, d m q • O.subtype ∘ e q) := by
  obtain ⟨σ, s1, s2⟩ := inrBound O LinearMap.id (fun _ h => h) (V.map d)
  let j := (Algebra.linearMap O K).compLeft (Fin n)
  choose e e1 e2 using fun q => Submodule.le_of_le_smul_of_le_jacobson_bot (N := ((V.restrictScalars O).comap j).map
    (d.restrictScalars O ∘ₗ j)) (Submodule.fg_span (Set.finite_range σ)) (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun q => by
      obtain ⟨⟨m, p, r⟩, i⟩ := s1 q
      obtain ⟨a, a1, a2⟩ := h m p (r ▸ i)
      rw [← r, ← add_sub_cancel (O.subtype ∘ a) m, map_add, s2 (d (m - _)) ⟨_, sub_mem p a1, rfl⟩]
      exact Submodule.add_mem_sup ⟨a, a1, rfl⟩ (sum_mem fun p _ => Submodule.smul_mem_smul (r := (⟨_,
        (O.valuation_le_one_iff _).1 (a2 p).le⟩ : O)) ((O.valuation_lt_one_iff _).2 (a2 p)) (Submodule.subset_span ⟨p, rfl⟩))))
    (Submodule.subset_span ⟨q, rfl⟩)
  refine ⟨e, e1, fun m p => (s2 _ ⟨m, p, rfl⟩).trans ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [map_smul, ← e2]; rfl

theorem yIdentity_7 (W : Submodule F (ι → F)) : ∃ V, polynomialIdentity φ hs V = W := by
  obtain ⟨f, f1, f2, f3Impl⟩ := Submodule.exists_fun_fin_finrank_span_eq F (W : Set (ι → F))
  choose b hb using fun j => hs.comp_left (f j)
  refine ⟨Submodule.span K (Set.range fun j => O.subtype ∘ b j), le_antisymm ?_ ((f2.trans W.span_eq).ge.trans
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ⟨b j, Submodule.subset_span ⟨j, rfl⟩, hb j⟩)))⟩
  rintro _ ⟨a, m, rfl⟩
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 m
  obtain rfl | z := eq_or_ne c 0
  · exact (congrArg (· ∈ W) (funext fun i => (congrArg φ (Subtype.ext (by simpa using (congrFun e i).symm))).trans
      (map_zero φ))).mpr (zero_mem W)
  obtain ⟨j, p, q⟩ := monicEqAlgebraMap (O := O) z
  have r : ∀ i, ((∑ k, ⟨_, q k⟩ * b k i : O) : K) = (c j)⁻¹ * a i := fun i => by
    simp [show (a i : K) = _ from (congrFun e i).symm, Finset.mul_sum, mul_assoc]
  have s : ∀ i, φ (∑ k, ⟨_, q k⟩ * b k i) = (∑ k, φ ⟨_, q k⟩ • f k) i := fun i => by simp [← hb]
  have w := sum_mem (t := .univ) fun k _ => W.smul_mem (φ ⟨_, q k⟩) (f1 k)
  obtain t | t := O.mem_or_inv_mem (c j)
  · exact (congrArg (· ∈ W) (funext fun i => (congrArg _ (s i).symm).trans ((map_mul φ _ _).symm.trans (congrArg φ
      (Subtype.ext ((congrArg _ (r i)).trans (mul_inv_cancel_left₀ p _))))))).mp (W.smul_mem (φ ⟨_, t⟩) w)
  have u : ∑ k, φ ⟨_, q k⟩ • f k = φ ⟨_, t⟩ • φ ∘ a := funext fun i => (s i).symm.trans ((congrArg φ
    (Subtype.ext (r i))).trans (map_mul φ ⟨_, t⟩ _))
  refine (W.smul_mem_iff fun z => one_ne_zero ((map_one φ).symm.trans (.trans (congrArg φ (Subtype.ext
    (inv_mul_cancel₀ p).symm)) (Fintype.linearIndependent_iff.1 f3Impl _ (u.trans (smul_eq_zero_of_left z _)) j)))).1 (u ▸ w)

variable (O) in
omit [Fintype ι] in
def MatrixSymCondition (A : Matrix ι ι K) : Prop := ∀ i j, O.valuation (A i j) < 1
variable [DecidableEq ι]
variable (O) in
def SingleLieSubalgebraCases {G : Type} [Group G] (v : G → Matrix ι ι K) (B : Set (Matrix ι ι K)) : Prop := ∀ W : Submodule K (ι → K), ∃ E,
  DiagonalMvPolynomialCondition O E ∧ (∀ w, E *ᵥ w ∈ W) ∧ (∀ w ∈ W, E *ᵥ w = w) ∧ ∀ s : ι → G, (∀ γ, ∃ i, MatrixSymCondition O ((1 - E) * v ((s i)⁻¹ * γ) * E) ∧
    MatrixSymCondition O ((1 - E) * v (γ⁻¹ * s i) * E)) → ∀ x ∈ B, DiagonalMvPolynomialCondition O x → MatrixSymCondition O ((1 - E) * x * E)
theorem subtypeEqA {A : Matrix ι ι K} (h : DiagonalMvPolynomialCondition O A) : ∃ a, O.subtype.mapMatrix a = A := ⟨of fun i j => ⟨_, h i j⟩, rfl⟩

theorem existsSubmoduleAnalyticAt {G : Type} [Group G] (m : G →* Matrix ι ι O) {B : LieSubalgebra K (Matrix ι ι K)}
    (o : SingleLieSubalgebraCases O (fun γ => O.subtype.mapMatrix (m γ)) B) (W : Submodule F (ι → F))
    (c : (Set.range fun γ => W.map (φ.mapMatrix (m γ)).mulVecLin).encard ≤ Fintype.card ι) :
    ∀ x ∈ lieSubalgebraMatrix φ hs B, W.map x.mulVecLin ≤ W := by
  rintro _ ⟨x, p, rfl⟩
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact fun w _ => Subsingleton.elim 0 w ▸ zero_mem W
  obtain ⟨V, rfl⟩ := yIdentity_7 (hs := hs) W
  obtain ⟨E, e0, e1, e2, o⟩ := o V
  obtain ⟨E, rfl⟩ := subtypeEqA e0
  have r1 : ∀ w, φ.mapMatrix E *ᵥ w ∈ polynomialIdentity φ hs V := hs.comp_left.forall.2 fun w =>
    ⟨E *ᵥ w, mapMatrixIdentity O.subtype E w ▸ e1 _, mapMatrixIdentity φ E w⟩
  have r2 : ∀ w ∈ polynomialIdentity φ hs V, φ.mapMatrix E *ᵥ w = w := by
    rintro _ ⟨w, q, rfl⟩
    exact (mapMatrixIdentity φ E w).symm.trans (congrArg _ (Subtype.val_injective.comp_left ((mapMatrixIdentity O.subtype E w).trans (e2 _ q))))
  have st : ∀ A, MatrixSymCondition O ((1 - O.subtype.mapMatrix E) * O.subtype.mapMatrix A * O.subtype.mapMatrix E) ↔
      (polynomialIdentity φ hs V).map (φ.mapMatrix A).mulVecLin ≤ polynomialIdentity φ hs V := fun A => by
    rw [← map_one O.subtype.mapMatrix, ← map_sub, ← map_mul, ← map_mul]
    refine ((forall₂_congr fun i j => (valuationIff_21 φ hs).symm).trans (Matrix.ext_iff (M := φ.mapMatrix _) (N := 0))).trans ?_
    simp only [map_mul, map_sub, map_one, ext_iff_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, zero_mulVec, sub_eq_zero]
    exact ⟨fun h _ ⟨w, q, e⟩ => e ▸ r2 w q ▸ (congrArg (· ∈ _) (h w)).mpr (r1 _), fun h w => (r2 _ (h ⟨_, r1 w, rfl⟩)).symm⟩
  obtain ⟨f, -, i⟩ := (Set.finite_of_encard_le_coe c).exists_injOn_of_encard_le (t := (Set.univ : Set ι)) (by simpa using c)
  have k : ∀ a b : G, (polynomialIdentity φ hs V).map (φ.mapMatrix (m a)).mulVecLin = (polynomialIdentity φ hs V).map (φ.mapMatrix (m b)).mulVecLin →
      (polynomialIdentity φ hs V).map (φ.mapMatrix (m (a⁻¹ * b))).mulVecLin ≤ polynomialIdentity φ hs V := fun a b e => by
    rw [map_mul, map_mul, mulVecLin_mul, Submodule.map_comp, ← e, ← Submodule.map_comp, ← mulVecLin_mul, ← map_mul,
      ← map_mul, inv_mul_cancel, map_one, map_one, mulVecLin_one, Submodule.map_id]
  refine (st x).1 (o (Function.invFun fun γ => f ((polynomialIdentity φ hs V).map (φ.mapMatrix (m γ)).mulVecLin)) (fun γ => ?_) _ p
    fun i j => (x i j).2)
  have := i ⟨_, rfl⟩ ⟨γ, rfl⟩ (Function.invFun_eq (f := fun γ => f ((polynomialIdentity φ hs V).map (φ.mapMatrix (m γ)).mulVecLin)) ⟨γ, rfl⟩)
  exact ⟨_, (st _).2 (k _ _ this), (st _).2 (k _ _ this.symm)⟩

variable [CharZero K]
def integrableGtNorm (τ : MatrixMvPolynomialCondition n K →ₗ[K] Matrix ι ι K) {V : subringInProof_5 n K} (s : Sub L V)
    (h : ∀ x ∈ V, ∀ y ∈ V, τ (ad L K x *ᵥ y) = τ x * τ y - τ y * τ x) : constantCoeffEqAdd s →ₗ⁅K⁆ Matrix ι ι K :=
  ⟨τ ∘ₗ V.subtype, fun {x y} => h _ x.2 _ y.2⟩
theorem submoduleSubgroup_7 {τ : MatrixMvPolynomialCondition n K →ₗ[K] Matrix ι ι K} {V : subringInProof_5 n K} {s : Sub L V} {h} (i : ∀ x ∈ V, τ x = 0 → x = 0)
    (k : LieAlgebra.IsKilling K (integrableGtNorm τ s h).range) : submoduleSubgroup_2 L V := submoduleSubgroup_5 s ((integrableGtNorm τ s h).equivRangeOfInjective
  ((injective_iff_map_eq_zero _).2 fun x z => Subtype.ext (i _ x.2 z))).symm.isKilling
omit [CharZero K] in
theorem submoduleSubgroup_6 {A B : subringInProof_5 n K} (a : submoduleSubgroup_2 L A) (b : submoduleSubgroup_2 L B) (c : ∀ x ∈ A, ∀ y ∈ B, ad L K x *ᵥ y = 0) : submoduleSubgroup_2 L (A ⊔ B) := by
  have k : ∀ x ∈ A, ∀ y ∈ B, ∀ x' ∈ A, ∀ y' ∈ B, ad L K (x + y) *ᵥ (x' + y') = ad L K x *ᵥ x' + ad L K y *ᵥ y' :=
    fun x p y q x' p' y' q' => by simp [addIdentity_2, add_mulVec, mulVec_add, c x p y' q', mulVecDotProductEq y x', c x' p' y q]
  refine ⟨fun _ m _ l => ?_, fun _ m h => ?_⟩ <;> obtain ⟨x, p, x', p', rfl⟩ := Submodule.mem_sup.1 m
  · obtain ⟨y, q, y', q', rfl⟩ := Submodule.mem_sup.1 l
    exact (congrArg (· ∈ _) (k x p x' p' y q y' q')).mpr (Submodule.add_mem_sup (a.1 x p y q) (b.1 x' p' y' q'))
  have h := fun y q y' q' => ((congrArg _ (k x p x' p' y q y' q')).trans (k x p x' p' _ (a.1 x p y q) _
    (b.1 x' p' y' q'))).symm.trans (h _ (Submodule.add_mem_sup q q'))
  rw [a.2 x p fun y q => by simpa [Lie.colIdentity] using h y q 0 (zero_mem B), b.2 x' p' fun y q => by
    simpa [Lie.colIdentity] using h 0 (zero_mem A) y q, add_zero]

variable [CharZero F] [IsAlgClosed K]
theorem lieAlgebraIsKilling_3 {τ : MatrixMvPolynomialCondition n K →ₗ[K] Matrix ι ι K} {V : subringInProof_5 n K} (s : submoduleSubgroup_2 L V) (h) {t : K} (ht : t ∉ O)
    (u : ∀ x ∈ V, (∀ a ∈ V, DiagonalMvPolynomialCondition O (τ a) → (τ x * τ a).trace ∈ O) → DiagonalMvPolynomialCondition O (τ x)) :
    LieAlgebra.IsKilling F (lieSubalgebraMatrix φ hs (integrableGtNorm τ s.1 h).range) :=
  lieAlgebraIsKilling_2 ht _ (fun Q q _ ⟨x, e⟩ => e ▸ s.perfectFieldResidueField (Q := Q.comap τ) (fun a p b r => (congrArg (· ∈ Q) (h a p b r)).mpr
    (q _ ⟨⟨a, p⟩, rfl⟩ _ ⟨⟨b, r⟩, rfl⟩)) x.2) (by rintro _ ⟨x, rfl⟩ a; exact u _ x.2 fun y p => a _ ⟨⟨y, p⟩, rfl⟩)

include hs in
theorem mvPolynomialIffHyperfilter (matrixInProof_6 : CharZeroIsAlgClosedCondition_34) {J} (hJImpl : J ∈ pts L) (hQ : ∀ q : ℚ, (q : K) ∈ O) {t : K} (ht : t ∉ O) {c₀ : ℕ} {U : subringInProof_5 n K}
    (d : Loc L ι c₀ O 1 U) (o : SingleLieSubalgebraCases O (fun γ : d.Γ => γ.1.2.1) (d.ρ '' U)) : submonoidInProof_5 L O 1 U := by
  obtain ⟨Z, 𝔢, 𝔰, e, ρ, Γ, ⟨⟨vIdentity_4, kUImpl, codRestrictDual, le⟩, ⟨matrixInProof_81, subalgebraMatrixOfReal⟩, it, fx⟩, ⟨he, subIdentity_4, 𝔱, tendstoGtCoeff, existsSubalgebraIsAlgebraic, mapMulMulNeZeroEq⟩, ⟨_, subInProof_14⟩, ⟨inj, rep⟩, grp⟩ := d
  dsimp only at o
  replace vIdentity_4 := submoduleSubgroup_4 vIdentity_4
  replace kUImpl := submoduleSubgroup_4 kUImpl
  replace codRestrictDual := submoduleSubgroup_4 codRestrictDual
  simp only [submonoidInProof_5, one_smul] at subIdentity_4 rep subInProof_14 ⊢
  have := nontrivialTensorProduct φ hs
  have ijImpl : Function.Injective (O.subtype.mapMatrix (m := ι)) := map_injective Subtype.val_injective
  have natDegreeEqQ : ∀ {x : MatrixMvPolynomialCondition n K}, subalgebraInProof O x → ∃ a, O.subtype ∘ a = x := fun h => ⟨fun i => ⟨_, h i⟩, rfl⟩
  have a1 : ∀ {x : MatrixMvPolynomialCondition n K}, subalgebraInProof O x → DiagonalMvPolynomialCondition O (ad L K x) := fun h => (natDegreeEqQ h).elim fun a e i j =>
    e ▸ algebraMapIdentity_2 O.subtype a ▸ (ad L O a i j).2
  have tr : ∀ {A B : FlipCondition n K}, DiagonalMvPolynomialCondition O A → DiagonalMvPolynomialCondition O B → (A * B).trace ∈ O := fun a b =>
    sum_mem fun i _ => mul_mem (S := Subring _) (s := O.toSubring.matrix) a b i i
  have a2 : ∀ {x : MatrixMvPolynomialCondition n K}, DiagonalMvPolynomialCondition O (ad L K x) → subalgebraInProof O x := fun {x} h => one_smul K x ▸ submonoidInProof_22 (V := ⊤) (φ := φ) (hs := hs)
    (fun y _ a => vEqZero_19 hJImpl fun z _ => (traceIdentityTraceMulCommEq z y).trans (a z ((hs.comp_left z).imp fun _ e => ⟨trivial, e⟩))) x trivial
    fun a _ p => traceIdentity (L := L) x a ▸ tr h (a1 p)
  have a3 : ∀ s ∈ 𝔱 ⊔ Z, ∀ c, Zd c (ad L K s) → subalgebraInProof O s := fun s m c z => a2 ((traceLeCard he subIdentity_4 (mapMulMulNeZeroEq s m)).1 c z)
  have or : ∀ u ∈ U, ∀ a ∈ 𝔢, u ⬝ᵥ isKillingDistinct L K *ᵥ a = 0 := fun u p a q => (traceIdentityTraceMulCommEq u a).trans (vIdentity_4.perfectFieldResidueField (Q := valuationLtOne_3 L u)
    (fun a p' b _ => (vecMulTransposeDotProductMulVecEq a b u).trans (by rw [show ad L K a *ᵥ u = 0 from subalgebraMatrixOfReal a p' u p]; simp)) q :)
  obtain ⟨π, p1, p2⟩ : ∃ π : End K (MatrixMvPolynomialCondition n K), (∀ a ∈ 𝔢, π a = 0) ∧ ∀ u ∈ U, π u = u := by
    obtain ⟨C, l, c⟩ := (Submodule.disjoint_def.2 fun x p q => kUImpl.2 x q fun y r => subalgebraMatrixOfReal x p _ (kUImpl.1 x q y r)).exists_isCompl
    exact ⟨.ofIsCompl c 0 U.subtype, fun a p => LinearMap.ofIsCompl_apply_left c ⟨a, l p⟩,
      fun a p => LinearMap.ofIsCompl_apply_right c ⟨a, p⟩⟩
  have p3Impl : ∀ s ∈ 𝔢 ⊔ U, π s ∈ U ∧ s - π s ∈ 𝔢 ∧ (subalgebraInProof O s → subalgebraInProof O (π s)) ∧
      ∀ s' ∈ 𝔢 ⊔ U, π (ad L K s *ᵥ s') = ad L K (π s) *ᵥ π s' := fun s m => by
    obtain ⟨a, p, u, q, rfl⟩ := Submodule.mem_sup.1 m
    rw [map_add, p1 a p, p2 u q, zero_add, add_sub_cancel_right]
    refine ⟨q, p, fun h i => (add_mem_cancel_left (subInProof_14 a p (fun b r w => ?_) i)).1 (h i), fun s m => ?_⟩
    · have := traceIdentity (L := L) _ b ▸ tr (a1 h) (a1 w)
      rwa [add_dotProduct, or u q b r, add_zero] at this
    obtain ⟨b, r, v, w, rfl⟩ := Submodule.mem_sup.1 m
    simp [addIdentity_2, add_mulVec, mulVec_add, mulVecDotProductEq u b, show ad L K b *ᵥ u = 0 from subalgebraMatrixOfReal b r u q, p1 b r, p2 v w,
      show ad L K a *ᵥ v = 0 from subalgebraMatrixOfReal a p v w, show π (ad L K a *ᵥ b) = 0 from p1 _ (vIdentity_4.1 a p b r),
      show π (ad L K u *ᵥ v) = ad L K u *ᵥ v from p2 _ (kUImpl.1 u q v w)]
  have hU : 𝔰.map π ≤ U := fun _ ⟨s, m, e⟩ => e ▸ (p3Impl s (le m)).1
  have sh : Sub L (𝔰.map π) := by
    rintro _ ⟨s, m, rfl⟩ _ ⟨s', m', rfl⟩
    exact ⟨_, codRestrictDual.1 s m s' m', (p3Impl s (le m)).2.2.2 s' (le m')⟩
  have submoduleInProof_71 : ∀ γ ∈ Γ, ∀ x ∈ 𝔰.map π, γ.1.1 *ᵥ x ∈ 𝔰.map π := fun γ a x m => by
    obtain ⟨g1, g2, -⟩ := (grp γ a).2.2 x (hU m)
    obtain ⟨s, m, rfl⟩ := m
    obtain ⟨s, m, b, q, r⟩ := Submodule.mem_sup.1 (g2 (sub_sub_cancel s (π s) ▸ sub_mem (Submodule.mem_sup_left m)
      (Submodule.mem_sup_right (p3Impl s (le m)).2.1)))
    exact ⟨s, m, by rw [← p2 _ g1, ← r, map_add, p1 b q, add_zero]⟩
  obtain ⟨τ, t1⟩ : ∃ τ : MatrixMvPolynomialCondition n F →ₗ[F] Matrix ι ι F, ∀ a t, O.subtype ∘ a ∈ U → O.subtype.mapMatrix t = ρ (O.subtype ∘ a) →
      φ.mapMatrix t = τ (φ ∘ a) := by
    obtain ⟨f, f1, f2⟩ := inrBound O LinearMap.id (fun _ h => h) U
    choose R hR using fun p => subtypeEqA ((rep _ (f1 p).1).2.1 (f1 p).2)
    refine ⟨Fintype.linearCombination F fun p => φ.mapMatrix (R p), fun a t m q => ?_⟩
    rw [show t = ∑ p, a p • R p from ijImpl (by
      rw [q, f2 _ m, map_sum, map_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [map_smul, ← hR]; rfl), map_sum]
    exact Finset.sum_congr rfl fun p _ => Matrix.ext fun _ _ => map_mul φ _ _
  have t2 := fun (a : MatrixMvPolynomialCondition n O) (m : O.subtype ∘ a ∈ 𝔰.map π) => subtypeEqA ((rep _ (hU m)).2.1 fun i => (a i).2)
  have t3Impl : ∀ x ∈ polynomialIdentity φ hs (𝔰.map π), ∀ y ∈ polynomialIdentity φ hs (𝔰.map π), τ (ad L F x *ᵥ y) = τ x * τ y - τ y * τ x := by
    rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    obtain ⟨s, u⟩ := t2 a p
    obtain ⟨t, v⟩ := t2 b q
    rw [← t1 a s (hU p) u, ← t1 b t (hU q) v, ← map_mul, ← map_mul, ← map_sub, ← colIdentityEqAlgebraMap]
    exact (t1 _ _ (colIdentityEqAlgebraMap O.subtype a b ▸ hU (sh _ p _ q)) (by
      rw [map_sub, map_mul, map_mul, u, v, colIdentityEqAlgebraMap]; exact ((rep _ (hU p)).1 _ (hU q)).symm)).symm
  have := codRestrictDual.isKillingDistinct
  have tt : ∀ x ∈ 𝔱, ∀ y ∈ 𝔱, ad L K x *ᵥ y = 0 := fun x p y q => xEqZero_2 hJImpl ((mulIdentity_3 x y).trans (sub_eq_zero.2
    ((traceLeCard he subIdentity_4 (mapMulMulNeZeroEq x (Submodule.mem_sup_left p))).2.1 _ (mapMulMulNeZeroEq y (Submodule.mem_sup_left q)))))
  let H : LieSubalgebra K (constantCoeffEqAdd codRestrictDual.1) := ⟨𝔱.comap 𝔰.subtype, fun p q => (congrArg (· ∈ 𝔱) (tt _ p _ q)).mpr (zero_mem _)⟩
  have := isCartanSubalgebraInProof (H := H) (fun x p y q => Subtype.ext (tt _ p _ q)) fun y a => existsSubalgebraIsAlgebraic _ y.2 fun x p => (mulVecDotProductEq _ x).trans
    (neg_eq_zero.2 ((traceLeCard he subIdentity_4 (mapMulMulNeZeroEq x (Submodule.mem_sup_left p))).2.2.elim fun B r => by
      rw [← r, ← mulVec_mulVec, ← mulVec_mulVec]
      exact (congrArg (B *ᵥ ·) (congrArg Subtype.val (a ⟨x, tendstoGtCoeff p⟩ p))).trans (mulVec_zero B)))
  obtain ⟨κ, _, ⟨b⟩⟩ := linearIndependentMemSubmodule H
  let σ := integrableGtNorm (ρ ∘ₗ π) codRestrictDual.1 fun x p y q => (congrArg ρ ((p3Impl x (le p)).2.2.2 y (le q))).trans
    ((rep _ (p3Impl x (le p)).1).1 _ (p3Impl y (le q)).1)
  have ih := fun i => (p3Impl _ (le (b.h i).2)).2.2.1 ((existsToLinAlgEquivToAlgHom b (integrableGtNorm (matrixInProof_14 L K) codRestrictDual.1 fun x _ y _ => mulIdentity_3 x y) i).elim
    (a3 _ (Submodule.mem_sup_left (b.h' i).2)))
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := tEqZero_7 b σ (φ := φ) (hs := hs) hQ fun i => (rep _ (p3Impl _ (le (b.h i).2)).1).2.1 (ih i)
  choose m hm using fun γ : Γ => subtypeEqA (grp _ γ.2).2.1
  let m' : Γ →* Matrix ι ι O := ⟨⟨m, ijImpl ((hm 1).trans (map_one _).symm)⟩, fun a b => ijImpl (by rw [map_mul, hm, hm, hm]; rfl)⟩
  have cjImpl : ∀ (γ : Γ) t, ∀ x ∈ 𝔰.map π, O.subtype.mapMatrix t = ρ x →
      O.subtype.mapMatrix (m γ * t * m γ⁻¹) = ρ (γ.1.1.1 *ᵥ x) := fun γ t x p q => by
    rw [map_mul, map_mul, q, hm, hm, ((grp _ γ.2).2.2 x (hU p)).2.2]
    exact γ.1.2.mul_inv_cancel_right _
  obtain ⟨q1Impl, q2Impl⟩ := matrixInProof_6 F ι (lieSubalgebraMatrix φ hs (H.map σ)) (integrableGtNorm τ (polynomialIdentityMembership sh) t3Impl).range (lieSubalgebraMatrix φ hs σ.range) _
    (φ.mapMatrix.toMonoidHom.comp m').toHomUnits.range (lieAlgebraIsKilling_3 (φ := φ) (hs := hs) kUImpl (fun x p => (rep x p).1) ht
      fun x p => (rep x p).2.2)
    (fun x p => (Submodule.span_le (p := (integrableGtNorm τ (polynomialIdentityMembership sh) t3Impl).range.toSubmodule)).2 (by
      rintro _ ⟨i, T, q, rfl⟩
      obtain ⟨a, r⟩ := natDegreeEqQ (ih i)
      exact ⟨⟨_, a, ⟨_, (b.h i).2, r.symm⟩, rfl⟩, (t1 a T (r ▸ (p3Impl _ (le (b.h i).2)).1) (r ▸ q)).symm⟩) (b1Impl x p))
    (by
      rintro _ ⟨⟨_, a, p, rfl⟩, rfl⟩
      obtain ⟨t, q⟩ := t2 a p
      exact ⟨t, p.elim fun s r => ⟨⟨s, r.1⟩, (congrArg ρ r.2).trans q.symm⟩, t1 a t (hU p) q⟩)
    (fun _ ⟨t, ⟨s, p⟩, q⟩ => ⟨t, ⟨⟨_, (p3Impl _ (le s.2)).1⟩, p⟩, q⟩)
    (fun x p => Submodule.span_mono (by
      rintro _ ⟨i, T, q, rfl⟩
      exact ⟨⟨T, ⟨_, (b.h' i).2, q.symm⟩, rfl⟩, (existsToLinAlgEquivToAlgHom b σ i).imp fun c z => (polynomialIdentity_48 (φ.mapMatrix (m := ι)) T (residueIdentity c)).trans
        ((congrArg φ.mapMatrix (ijImpl ((polynomialIdentity_48 _ T _).symm.trans (by rw [q, map_zero]; exact z)))).trans (map_zero _))⟩) (b1Impl x p))
    (fun x p => ⟨by
      rintro ⟨t, ⟨y, q, r⟩, rfl⟩ _ ⟨t', ⟨y', q', r'⟩, rfl⟩
      rw [Ring.lie_def, ← map_mul, ← map_mul, show t' * t = t * t' from ijImpl (by
        rw [map_mul, map_mul, ← r, ← r']
        exact sub_eq_zero.1 ((σ.map_lie y' y).symm.trans ((congrArg σ (Subtype.ext (tt _ q' _ q))).trans (map_zero σ)))),
        sub_self], b2Impl x p⟩) b3Impl
    (by
      rintro _ ⟨γ, rfl⟩
      have k : ∀ t, φ.mapMatrix (m γ * t * m γ⁻¹) = _ := fun t => (map_mul _ _ _).trans (congrArg (· * _) (map_mul _ _ _))
      constructor
      · rintro _ ⟨⟨_, a, p, rfl⟩, rfl⟩
        obtain ⟨t, q⟩ := t2 a p
        obtain ⟨g, r⟩ := subtypeEqA (grp _ γ.2).1
        have u : O.subtype ∘ (g *ᵥ a) = γ.1.1.1 *ᵥ (O.subtype ∘ a) := (mapMatrixIdentity _ g a).trans (congrArg (· *ᵥ _) r)
        exact ⟨⟨_, g *ᵥ a, u ▸ submoduleInProof_71 _ γ.2 _ p, rfl⟩, (t1 _ _ (u ▸ hU (submoduleInProof_71 _ γ.2 _ p)) (u ▸ cjImpl γ t _ p q)).symm.trans
          ((k t).trans (congrArg (_ * · * _) (t1 a t (hU p) q)))⟩
      · rintro _ ⟨t, ⟨s, q⟩, rfl⟩
        obtain ⟨s', p, r⟩ := submoduleInProof_71 _ γ.2 _ ⟨s.1, s.2, rfl⟩
        exact ⟨_, ⟨⟨s', p⟩, (congrArg ρ r).trans (cjImpl γ t _ ⟨s.1, s.2, rfl⟩ q.symm).symm⟩, k t⟩)
    fun W c => existsSubmoduleAnalyticAt m' (B := (integrableGtNorm ρ kUImpl.1 fun x p => (rep x p).1).range) (fun V => (o V).imp fun E h => ⟨h.1, h.2.1, h.2.2.1, fun s a _ ⟨x, r⟩ => h.2.2.2 s
      (fun γ => (a γ).imp fun i p => by simp only [← hm]; exact p) _ ⟨x.1, x.2, r⟩⟩) W (le_trans (Set.encard_le_encard
        (by rintro _ ⟨γ, rfl⟩; exact ⟨_, ⟨γ, rfl⟩, rfl⟩)) c)
  obtain ⟨f, f1, f2⟩ := subtypeIdentity_2 (O := O) (ι := ι × ι) ((LinearMap.pi fun p => entryLinearMap K K p.1 p.2) ∘ₗ ρ) (𝔰.map π)
    fun x p i => by
      obtain ⟨t, q⟩ := subtypeEqA (A := ρ x) fun j k => i (j, k)
      obtain ⟨⟨_, a, r, rfl⟩, u⟩ := q1Impl.ge ⟨t, p.elim fun s r => ⟨⟨s, r.1⟩, (congrArg ρ r.2).trans q.symm⟩, rfl⟩
      obtain ⟨t', q'⟩ := t2 a r
      refine ⟨a, r, fun j => show O.valuation (ρ _ j.1 j.2) < 1 from ?_⟩
      rw [map_sub, ← q, ← q', ← map_sub]
      exact (valuationIff_21 φ hs).1 ((map_sub φ _ _).trans (sub_eq_zero.2 (congrFun₂ ((t1 a t' (hU r) q').trans u) _ _).symm))
  have w1Impl : submoduleSubgroup_2 L (polynomialIdentity φ hs (𝔰.map π)) := submoduleSubgroup_7 (by
    rintro _ ⟨a, p, rfl⟩ z
    obtain ⟨t, q⟩ := t2 a p
    have := inj (hU p) (hU (sum_mem fun j _ => Submodule.smul_mem _ _ (f1 j))) (Matrix.ext fun i j => congrFun (f2 _ p) (i, j))
    rw [show a = ∑ j : ι × ι, t j.1 j.2 • f j from funext fun i => Subtype.ext ((congrFun this i).trans (by
      simp only [LinearMap.comp_apply, ← q]; simp))]
    have z : ∀ i j, φ (t i j) = 0 := congrFun₂ ((t1 a t (hU p) q).trans z)
    exact funext fun i => by simp [z]) (q1Impl ▸ q2Impl)
  have w2Impl : submoduleSubgroup_2 L (polynomialIdentity φ hs 𝔢) := submoduleSubgroup_7 (τ := matrixInProof_14 L F) (s := polynomialIdentityMembership vIdentity_4.1) (h := fun x _ y _ => mulIdentity_3 x y)
    (fun x _ => xEqZero_2 hJImpl) (by
      refine (congrArg (fun S : LieSubalgebra F (FlipCondition n F) => LieAlgebra.IsKilling F S) (le_antisymm ?_ ?_)).mpr
        (lieAlgebraIsKilling_3 (φ := φ) (hs := hs) (τ := matrixInProof_14 L K) vIdentity_4 (fun x _ y _ => mulIdentity_3 x y) ht fun x p a => a1 (subInProof_14 x p fun y q r =>
          traceIdentity (L := L) x y ▸ a y q (a1 r)))
      · rintro _ ⟨⟨_, a, p, rfl⟩, rfl⟩
        exact ⟨ad L O a, ⟨⟨_, p⟩, (algebraMapIdentity_2 (L := L) O.subtype a).symm⟩, algebraMapIdentity_2 φ a⟩
      · rintro _ ⟨t, ⟨⟨x, p⟩, q⟩, rfl⟩
        obtain ⟨a, rfl⟩ := natDegreeEqQ (a2 (x := x) fun i j => (congrArg (· ∈ O) (congrFun₂ q i j)).mpr (t i j).2)
        obtain rfl : ad L O a = t := map_injective Subtype.val_injective ((algebraMapIdentity_2 O.subtype a).trans q)
        exact ⟨⟨_, a, p, rfl⟩, (algebraMapIdentity_2 (L := L) φ a).symm⟩)
  have l := sup_le_sup_left hU 𝔢
  have pm : 𝔢 ⊔ 𝔰.map π ≤ (𝔰.map π).comap π := sup_le (fun a p => (congrArg (· ∈ 𝔰.map π) (p1 a p)).mpr (zero_mem _))
    fun a p => (congrArg (· ∈ 𝔰.map π) (p2 a (hU p))).mpr p
  have mp : ∀ x ∈ 𝔢 ⊔ U, π x ∈ 𝔰.map π → x ∈ 𝔢 ⊔ 𝔰.map π := fun x p q =>
    sub_add_cancel x (π x) ▸ Submodule.add_mem_sup (p3Impl x p).2.1 q
  have kkImpl := submoduleSubgroup_6 vIdentity_4 kUImpl subalgebraMatrixOfReal
  have submoduleExpSym : polynomialIdentity φ hs 𝔢 ⊔ polynomialIdentity φ hs (𝔰.map π) = polynomialIdentity φ hs (𝔢 ⊔ 𝔰.map π) := le_antisymm (sup_le
    (fun _ a => a.imp fun _ p => ⟨Submodule.mem_sup_left p.1, p.2⟩) fun _ a => a.imp fun _ p =>
      ⟨Submodule.mem_sup_right p.1, p.2⟩) (by
    rintro _ ⟨a, p, rfl⟩
    obtain ⟨c, q⟩ := natDegreeEqQ ((p3Impl _ (l p)).2.2.1 fun i => (a i).2)
    exact sub_add_cancel (φ ∘ a) (φ ∘ c) ▸ Submodule.add_mem_sup ⟨a - c, (q ▸ (p3Impl _ (l p)).2.1 : _ - O.subtype ∘ c ∈ 𝔢),
      funext fun _ => map_sub φ _ _⟩ ⟨c, q ▸ pm p, rfl⟩)
  have := algebIdentity hQ (fun x p y q => mp _ (kkImpl.1 x (l p) y (l q)) ((congrArg (· ∈ 𝔰.map π) ((p3Impl x (l p)).2.2.2 y (l q))).mpr
    (sh _ (pm p) _ (pm q)))) (submoduleExpSym ▸ submoduleSubgroup_6 w2Impl w1Impl (by
      rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
      exact polynomialIdentityEqZero (subalgebraMatrixOfReal _ p _ (hU q)))) (it.trans (Submodule.span_mono fun z a =>
        ⟨a.1, a3 z (Submodule.mem_sup_right a.1) _ a.2, _, a.2⟩)) hJImpl kkImpl l (sup_assoc Z 𝔢 U ▸ matrixInProof_81) fun a h =>
    show _ ≤ LinearMap.ker (ad L K a).mulVecLin from sup_le (fun x p => h x (Submodule.mem_sup_right
      (Submodule.mem_sup_left p))) (fx a fun x p => h x (sup_le (sup_le_sup_left le_sup_left Z)
        (fun s q => Submodule.mem_sup_right (mp s (le q) ⟨s, q, rfl⟩)) p))
  refine fun x p h => one_smul K x ▸ this x (Submodule.mem_sup_right p) fun a q r => ?_
  rw [← sub_add_cancel a (π a), mulVec_add, dotProduct_add, or x p _ (p3Impl a q).2.1, zero_add]
  exact h _ (p3Impl a q).1 ((p3Impl a q).2.2.1 r)

end PureShimura.BinaryPolynomialImpl.W
