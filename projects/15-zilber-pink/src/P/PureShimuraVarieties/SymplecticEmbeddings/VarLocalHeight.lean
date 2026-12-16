import P.PureShimuraVarieties.SymplecticEmbeddings.MapLieDerivedSeries
import P.PureShimuraVarieties.SymplecticEmbeddings.ProveClosedDistanceConstraints
import P.PureShimuraVarieties.SymplecticEmbeddings.IsPrincipal
import P.PureShimuraVarieties.HermitianSymmetricDomains.StatementEqProofType2

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl.subgroupInProof_3
open Matrix Complex PureShimura.L PureShimura.SymplecticEmbeddings W
open SiegelModularVarieties (matrixSymplecticGroup toR ofRealIdentity)
open PadicPlaces (valuationSubringArithmeticAction)
open Lie (colIdentity)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {n g : ℕ} {L : LieLattice n} {ι κ K K' : Type} [Fintype ι] [DecidableEq ι] [Field K] [Field K']
theorem kMembership (f : K →+* K') {s : Set (Matrix ι ι K)} {B : Subalgebra K' (Matrix ι ι K')} (h : ∀ a ∈ s, a.map f ∈ B) {x}
    (m : x ∈ Algebra.adjoin K s) : x.map f ∈ B := by
  change f.mapMatrix x ∈ B
  induction m using Algebra.adjoin_induction with
  | mem x m => exact h x m
  | algebraMap r => exact Set.mem_of_eq_of_mem (Matrix.diagonal_map (map_zero f)) (B.algebraMap_mem (f r))
  | add x y _ _ p q => rw [map_add]; exact add_mem p q
  | mul x y _ _ p q => rw [map_mul]; exact mul_mem p q
omit [Fintype ι] [DecidableEq ι] in
theorem matrixIdentity_455 [CharZero K] [CharZero K'] (f : K →+* K') (ρ : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] Matrix ι ι ℚ) (x : MatrixMvPolynomialCondition n K) :
    (matrixInProof_30 ρ K x).map f = matrixInProof_30 ρ K' (f ∘ x) := by
  ext i j; simp [matrixInProof_30, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem subringIffIsLocalRing (f : K →+* K') (c : K) (x : κ → K) : f ∘ (c • x) = f c • (f ∘ x) := funext fun _ => map_mul f _ _
def isPullbackSpec (f : K →+* K') (W : Submodule K' (κ → K')) : Submodule K (κ → K) where
  carrier := {x | f ∘ x ∈ W}
  add_mem' {a b} p q := show f ∘ (a + b) ∈ W from (funext fun _ => map_add f _ _ : f ∘ (a + b) = f ∘ a + f ∘ b) ▸ add_mem p q
  zero_mem' := Set.mem_of_eq_of_mem (x := f ∘ (0 : κ → K)) (funext fun _ => map_zero f) W.zero_mem
  smul_mem' c x p := show f ∘ (c • x) ∈ W from subringIffIsLocalRing f c x ▸ W.smul_mem _ p
theorem xMembership_37 {f : K →+* K'} {W : Submodule K' (κ → K')} {x z} (e : f ∘ x = z) (m : z ∈ W) : x ∈ isPullbackSpec f W := show f ∘ x ∈ W from e ▸ m
theorem comapIdentityIdentity_27 [CharZero K] (f : K →+* ℂ) (x : MatrixMvPolynomialCondition n ℚ) : (f ∘ fun i => (x i : K)) = comapIdentity (isAdicCompleteIdeal x) :=
  funext fun _ => (map_ratCast f _).trans (ofReal_ratCast _).symm
theorem toCMemIntegralBound_2 {U : CoeffConstantZeroCondition n} {x} (m : x ∈ U) : comapIdentity (isAdicCompleteIdeal x) ∈ integralBound U := Submodule.subset_span ⟨x, m, rfl⟩
theorem integralBoundBound_2 {U V : CoeffConstantZeroCondition n} (h : U ≤ V) : integralBound U ≤ integralBound V := integralBoundLeLinearMap fun _ m => toCMemIntegralBound_2 (h m)
theorem integralBoundEqZero_5 {M : Type} [AddCommGroup M] [Module ℂ M] {U V : CoeffConstantZeroCondition n} (B : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] M)
    (h : ∀ x ∈ U, ∀ z ∈ V, B (comapIdentity (isAdicCompleteIdeal x)) (comapIdentity (isAdicCompleteIdeal z)) = 0) : ∀ x ∈ integralBound U, ∀ z ∈ integralBound V, B x z = 0 := fun x a _ b =>
  integralBoundLeLinearMap (W := LinearMap.ker (B x)) (fun z b => integralBoundLeLinearMap (W := LinearMap.ker (B.flip _)) (fun x a => h x a z b) a) b
variable (L) in
def mulVecBilinMatrix : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] MatrixMvPolynomialCondition n ℂ := mulVecBilin ℂ ℂ ∘ₗ matrixInProof_14 L ℂ
theorem comapIdentityIdentity_35 (x z : MatrixMvPolynomialCondition n ℚ) : ad L ℂ (comapIdentity (isAdicCompleteIdeal x)) *ᵥ comapIdentity (isAdicCompleteIdeal z) = comapIdentity (isAdicCompleteIdeal (ad L ℚ x *ᵥ z)) := by rw [← matrixIdentityMapNegEq_2, comapIdentityIdentity_8, colIdentity]
theorem integralBoundEqZero_4 {U V : CoeffConstantZeroCondition n} (h : ∀ x ∈ U, ∀ z ∈ V, ad L ℚ z *ᵥ x = 0) : ∀ x ∈ integralBound U, ∀ z ∈ integralBound V, ad L ℂ x *ᵥ z = 0 :=
  integralBoundEqZero_5 (mulVecBilinMatrix L) fun x a z b => (comapIdentityIdentity_35 x z).trans (by rw [mulVecDotProductEq, h x a z b, neg_zero, comapIdentityEqCastHom]; exact funext fun _ => Rat.cast_zero)
theorem eqBotIffNegMem {V : subringInProof_5 n ℂ} (h : submoduleSubgroup_2 L V) : SubColIdentityCondition L V := ⟨h.1, fun I l s a => eq_bot_iff.2 fun x m => h.2 x (l m) fun y p =>
  a x m _ (mulVecDotProductEq (L := L) x y ▸ neg_mem (s y p x m))⟩

variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ} {τ : SiegelModularVarieties.Pt g} {i : matrixSymplecticGroup g ℚ}
theorem integralBoundEqMatrix_3 (h : ∀ x ∈ U, ∀ x' ∈ U, ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) : ∀ x ∈ integralBound U, ∀ z ∈ integralBound U,
    matrixInProof_30 ρ ℂ (ad D.L ℂ x *ᵥ z) = matrixInProof_30 ρ ℂ x * matrixInProof_30 ρ ℂ z - matrixInProof_30 ρ ℂ z * matrixInProof_30 ρ ℂ x := fun x a z b => sub_eq_zero.1
  (integralBoundEqZero_5 ((mulVecBilinMatrix D.L).compr₂ (matrixInProof_30 ρ ℂ) - LinearMap.compl₁₂ (LinearMap.mul ℂ (matrixSymplecticGroup g ℂ) - (LinearMap.mul ℂ _).flip) (matrixInProof_30 ρ ℂ) (matrixInProof_30 ρ ℂ)) (fun x a z b =>
    sub_eq_zero.2 (by
      change matrixInProof_30 ρ ℂ (ad D.L ℂ _ *ᵥ _) = matrixInProof_30 ρ ℂ _ * matrixInProof_30 ρ ℂ _ - matrixInProof_30 ρ ℂ _ * matrixInProof_30 ρ ℂ _
      rw [comapIdentityIdentity_35]; simp only [comapIdentityEqCastHom, matrixEqCast, h x a z b]
      exact (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans (by rw [map_mul, map_mul]; rfl))) x a z b)
theorem matrixIdentity_753 [CharZero K] (f : K →+* ℂ) {Λ : matrixSymplecticGroup g K} {w : MatrixMvPolynomialCondition D.n K} (h : ∀ x ∈ U, Λ * matrixInProof_30 ρ K (fun i => x i) -
    matrixInProof_30 ρ K (fun i => x i) * Λ = matrixInProof_30 ρ K (ad D.L K w *ᵥ fun i => x i)) : ∀ x ∈ integralBound U,
      Λ.map f * matrixInProof_30 ρ ℂ x - matrixInProof_30 ρ ℂ x * Λ.map f = matrixInProof_30 ρ ℂ (ad D.L ℂ (f ∘ w) *ᵥ x) :=
  integralBoundLeLinearMap (W := LinearMap.eqLocus ((LinearMap.mulLeft ℂ _ - LinearMap.mulRight ℂ _) ∘ₗ matrixInProof_30 ρ ℂ) (matrixInProof_30 ρ ℂ ∘ₗ mulVecBilinMatrix D.L (f ∘ w))) fun x m => by
    have := congrArg f.mapMatrix (h x m)
    simp only [map_sub, map_mul, RingHom.mapMatrix_apply, matrixIdentity_455, colIdentityEqAlgebraMap, comapIdentityIdentity_27] at this
    exact this
theorem castHomIdentity_2 (φ : ℂ →ₗ[ℚ] ℚ) (A : FlipCondition n ℚ) (x : MatrixMvPolynomialCondition n ℂ) : φ ∘ (A.map (Rat.castHom ℂ) *ᵥ x) = A *ᵥ (φ ∘ x) :=
  funext fun i => by simp [mulVec, dotProduct, ← Rat.smul_def]
theorem yEqZero_7 (h : y ∈ D.X) (t : ∀ b ∈ submoduleInProof_2 U, ad D.L ℝ y *ᵥ b ∈ submoduleInProof_2 U) (x : MatrixMvPolynomialCondition D.n ℂ) (p : ∀ b ∈ integralBound U, ad D.L ℂ b *ᵥ x = 0)
    (q : ∀ z, (∀ b ∈ integralBound U, ad D.L ℂ b *ᵥ z = 0) → (ad D.L ℂ x * ad D.L ℂ z).trace = 0) : x = 0 := by
  have k : ∀ z ∈ submoduleInProof_2 (D.cenImpl U), ad D.L ℝ y *ᵥ z ∈ submoduleInProof_2 (D.cenImpl U) := fun z m => submoduleIff_4.2 fun b o => by
    rw [arithmeticEqMvPolynomial, submoduleIff_4.1 m b o, submoduleIff_4.1 m _ (mulVecDotProductEq (L := D.L) b y ▸ neg_mem (t b o)), mulVec_zero, add_zero]
  refine funext fun j => (Module.Basis.ofVectorSpace ℚ ℂ).ext_elem fun o => ?_
  change (Module.Basis.ofVectorSpace ℚ ℂ).coord o _ = (Module.Basis.ofVectorSpace ℚ ℂ).coord o 0
  generalize (Module.Basis.ofVectorSpace ℚ ℂ).coord o = φ
  have m : isAdicCompleteIdeal (φ ∘ x) ∈ submoduleInProof_2 (D.cenImpl U) := submoduleMembership (cenIff.2 fun b o => by
    rw [← castHomIdentity_2, algebraMapIdentity_2, show Rat.castHom ℂ ∘ b = comapIdentity (isAdicCompleteIdeal b) from (comapIdentityEqCastHom b).symm, p _ (toCMemIntegralBound_2 o)]; exact funext fun _ => map_zero φ)
  refine (Rat.cast_eq_zero (α := ℝ).1 (congrFun (by_contra fun n => (matrixNeg h n).ne ?_ : isAdicCompleteIdeal (φ ∘ x) = 0) j)).trans (map_zero φ).symm
  refine (submoduleIff (W := LinearMap.ker (dotProductBilin ℝ ℝ (isAdicCompleteIdeal (φ ∘ x)) ∘ₗ (isKillingDistinct D.L ℝ).mulVecLin))).2 (fun w o => ?_)
    (matrixEqAdd_8 (y := y) _ ▸ add_mem m (Submodule.smul_mem _ _ (k _ (k _ m))))
  have := congrArg (fun c => (φ c : ℝ)) ((traceIdentity _ _).trans (q _ fun b u => (mulVecDotProductEq _ _).trans (neg_eq_zero.2
    (integralBoundEqZero_4 (fun x a z b => cenIff.1 a z b) _ (toCMemIntegralBound_2 o) b u))))
  change isAdicCompleteIdeal (φ ∘ x) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ isAdicCompleteIdeal w = 0
  rw [show isKillingDistinct D.L ℂ *ᵥ comapIdentity (isAdicCompleteIdeal w) = fun i => ((isKillingDistinct D.L ℚ *ᵥ w) i : ℂ) by ext; simp [isKillingDistinct, mulVec, dotProduct, comapIdentity, isAdicCompleteIdeal]] at this
  rw [show isKillingDistinct D.L ℝ *ᵥ isAdicCompleteIdeal w = fun i => ((isKillingDistinct D.L ℚ *ᵥ w) i : ℝ) by ext; simp [isKillingDistinct, mulVec, dotProduct, isAdicCompleteIdeal]]
  rw [dotProduct_comm] at this ⊢
  simp only [dotProduct, ← Rat.smul_def, map_sum, map_smul, map_zero] at this
  simpa [dotProduct, isAdicCompleteIdeal] using this
theorem castEqMatrix_2 (h : subfieldInProof_2 y U ρ τ i) : ∀ x ∈ integralBound U, i.map Rat.cast * matrixInProof_30 ρ ℂ x = matrixInProof_30 ρ ℂ x * i.map Rat.cast := fun x m => sub_eq_zero.1
  ((matrixIdentity_753 (Rat.castHom ℂ) (w := 0) (fun x m => by
    rw [valueEqZero, zero_mulVec, map_zero, matrixEqCast]; exact sub_eq_zero.2 (h.im.2.2 x m)) x m).trans (by
      rw [show Rat.castHom ℂ ∘ (0 : MatrixMvPolynomialCondition D.n ℚ) = 0 from funext fun _ => map_zero _, valueEqZero, zero_mulVec, map_zero]))
theorem adjoinMembership_19 (h : subfieldInProof_2 y U ρ τ i) {m : ℕ} {σ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] FlipCondition m ℂ} (s : subMembershipSubalgebra y U σ) {S : Set (MatrixMvPolynomialCondition D.n ℂ)} (l : S ⊆ integralBound U) {x}
    (a : x ∈ integralBound U) (b : matrixInProof_30 ρ ℂ x ∈ Algebra.adjoin ℂ (matrixInProof_30 ρ ℂ '' S ∪ {i.map Rat.cast})) : σ x ∈ Algebra.adjoin ℂ (σ '' S) := by
  have u := h.un m σ s 1
  rw [one_smul] at u
  set F := FreeAlgebra.lift ℂ fun x : U => (ρ x).map (Rat.cast : ℚ → ℂ)
  set F' := FreeAlgebra.lift ℂ fun x : U => σ (comapIdentity (isAdicCompleteIdeal x))
  set j := i.map (Rat.cast : ℚ → ℂ)
  have k : ∀ x ∈ integralBound U, ∃ p, F p = matrixInProof_30 ρ ℂ x ∧ F' p = σ x := fun x a => (integralBoundLeLinearMap (W := (LinearMap.range (F.toLinearMap.prod
    F'.toLinearMap)).comap ((matrixInProof_30 ρ ℂ).prod σ)) (fun x m => ⟨FreeAlgebra.ι ℂ ⟨x, m⟩, Prod.ext ((FreeAlgebra.lift_ι_apply _ _).trans
      ((congrArg _ (comapIdentityEqCastHom x)).trans (matrixEqCast ρ ℂ x)).symm) (FreeAlgebra.lift_ι_apply _ _)⟩) a).imp fun _ => Prod.ext_iff.1
  have c : ∀ p, Commute (1 + I • j) (F p) := fun p => (Commute.one_left _).add_left (Commute.smul_left (by
    induction p with
    | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right _ _
    | grade1 x => rw [FreeAlgebra.lift_ι_apply, ← matrixEqCast, ← comapIdentityEqCastHom]; exact castEqMatrix_2 h _ (toCMemIntegralBound_2 x.2)
    | mul a b p q => rw [map_mul]; exact p.mul_right q
    | add a b p q => rw [map_add]; exact p.add_right q) I)
  have jjImpl : j * j = -1 := (map_mul (Rat.castHom ℂ).mapMatrix i i).symm.trans (by rw [h.im.1, map_neg, map_one])
  have z : ∀ b ∈ Algebra.adjoin ℂ (matrixInProof_30 ρ ℂ '' S ∪ {j}), ∃ p, (1 + I • j) * b = (1 + I • j) * F p ∧ F' p ∈ Algebra.adjoin ℂ (σ '' S) :=
    fun b m => by
      induction m using Algebra.adjoin_induction with
      | mem x m =>
        obtain ⟨x, m, rfl⟩ | rfl := m
        · exact (k x (l m)).imp fun p e => ⟨by rw [e.1], Algebra.subset_adjoin ⟨x, m, by rw [e.2]⟩⟩
        · refine ⟨-I • 1, ?_, by rw [map_smul, map_one]; exact Subalgebra.smul_mem _ (one_mem _) _⟩
          rw [map_smul, map_one, mul_smul_comm, mul_one, add_mul, one_mul, smul_mul_assoc, jjImpl, smul_add, smul_smul, neg_mul, I_mul_I]; module
      | algebraMap r => exact ⟨algebraMap _ _ r, by rw [AlgHom.commutes], by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r⟩
      | add x y _ _ p q =>
        obtain ⟨p, a, b⟩ := p; obtain ⟨q, a', b'⟩ := q
        exact ⟨p + q, by rw [map_add, mul_add, mul_add, a, a'], map_add F' p q ▸ add_mem b b'⟩
      | mul x y _ _ p q =>
        obtain ⟨p, a, b⟩ := p; obtain ⟨q, a', b'⟩ := q
        exact ⟨p * q, by rw [map_mul, ← mul_assoc, a, (c p).eq, mul_assoc, a', ← mul_assoc, ← (c p).eq, mul_assoc],
          map_mul F' p q ▸ mul_mem b b'⟩
  obtain ⟨p, e, o⟩ := z _ b
  obtain ⟨q, e1, e2⟩ := k x a
  rwa [← e2, sub_eq_zero.1 ((map_sub F' q p).symm.trans (u _ (by rw [map_sub, mul_sub, e1, e, sub_self])))]
theorem addLeN (h : y ∈ D.X) {x : MatrixMvPolynomialCondition D.n ℂ} : D.natDegreeNeEval_2 y *ᵥ x = x ∨ D.pm y *ᵥ x = x ↔
    ad D.L ℂ (I • comapIdentity y) *ᵥ x = x ∨ ad D.L ℂ (I • comapIdentity y) *ᵥ x = -x := by
  have c := comapIdentity_5 (bijSubMembershipMem h)
  rw [comapIdentityIdentity_2, comapIdentityIdentity_5, matrixMapSmulEq, ← homogeneousComponentEqBind, or_comm]
  refine ⟨Or.imp (fun e => by conv_lhs => rw [← e, mulVec_mulVec, mulIdentity_212 c, e]) (mvPolynomialInProof_6.wt c), Or.imp (fun e => ?_) fun e => ?_⟩
  · rw [noncommRing_2, smul_mulVec, add_mulVec, ← mulVec_mulVec, e, e]; module
  · rw [noncommRing, smul_mulVec, sub_mulVec, ← mulVec_mulVec, e, mulVec_neg, e]; module
def varLocalHeight {V : subringInProof_5 n ℂ} (s : Lie.Sub L V) (σ : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (h : ∀ x ∈ V, ∀ z ∈ V, σ (ad L ℂ x *ᵥ z) = σ x * σ z - σ z * σ x) : constantCoeffEqAdd s →ₗ⁅ℂ⁆ Matrix ι ι ℂ :=
  ⟨σ ∘ₗ V.subtype, fun {x y} => h _ x.2 _ y.2⟩
theorem castHomIdentity_5 {ω} (o : ω ∈ PureShimura.W.TrdegOverCondition_2 D) (z v : MatrixMvPolynomialCondition D.n ℂ) :
    ad D.L ℂ z *ᵥ ω.map (Rat.castHom ℂ) *ᵥ v = ω.map (Rat.castHom ℂ) *ᵥ ad D.L ℂ z *ᵥ v := by
  refine (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) ?_).trans (mulVec_mulVec _ _ _).symm)
  refine integralBoundLeLinearMap (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulRight ℂ _ ∘ₗ matrixInProof_14 D.L ℂ) (LinearMap.mulLeft ℂ _ ∘ₗ matrixInProof_14 D.L ℂ))
    (fun q _ => ?_) (toCMemIntegralBound.2 fun _ => trivial)
  change ad D.L ℂ _ * _ = _ * ad D.L ℂ _
  rw [← comapIdentityIdentity_27 (Rat.castHom ℂ), ← algebraMapIdentity_2, ← Matrix.map_mul, ← Matrix.map_mul]
  rw [o]
theorem subIsSymm (t : valuationSubringArithmeticAction) (x : MatrixMvPolynomialCondition n ℂ) : t ∘ t.symm ∘ x = x := funext fun _ => t.apply_symm_apply _
theorem expIdentity (hy : y ∈ D.X) (t : valuationSubringArithmeticAction) (z : MatrixMvPolynomialCondition D.n ℂ) : colIdentity D.L ℂ (t ∘ (I • comapIdentity y)) (colIdentity D.L ℂ (t ∘ (I • comapIdentity y))
    (colIdentity D.L ℂ (t ∘ (I • comapIdentity y)) z)) = colIdentity D.L ℂ (t ∘ (I • comapIdentity y)) z := by
  have := congrArg (fun A => t ∘ (A *ᵥ (t.symm ∘ z))) (comapIdentity_5 (bijSubMembershipMem hy))
  simp only [homogeneousComponentEqBind, ← matrixMapSmulEq, ← mulVec_mulVec] at this
  change t ∘ colIdentity _ _ _ (colIdentity _ _ _ (colIdentity _ _ _ _)) = t ∘ colIdentity _ _ _ _ at this
  simpa only [colIdentityVecMulTransposeEq, subIsSymm] using this
theorem mvPolynomialEqRange {Z E H V W : subringInProof_5 D.n ℂ} (submatrixEqMul : submoduleSubgroup_2 D.L V) (s : mvPolynomialInProof_2 (𝔤 := G D.L ℂ) Z E H (constantCoeffEqAdd submatrixEqMul.1)) (mulBoundInProof_3 : integralBound U = Z ⊔ (E ⊔ V)) (t : valuationSubringArithmeticAction)
    {l : List (FlipCondition D.n ℂ)} (l1 : ∀ A ∈ l, ∃ Z ∈ integralBound U, ad D.L ℂ Z ^ 3 = 0 ∧ A = D.e2 Z)
    (l2Impl : ∀ w, t ∘ w ∈ W → t ∘ ((l.prod * homogeneousComponentEqBind D.L (comapIdentity y) * l.prod⁻¹) *ᵥ w) ∈ W) : ∃ α α' : Module.End ℂ (G D.L ℂ),
    submonoidInProof_4 (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : subringInProof_5 D.n ℂ) (constantCoeffEqAdd submatrixEqMul.1) α ∧
    submonoidInProof_4 (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : subringInProof_5 D.n ℂ) (constantCoeffEqAdd submatrixEqMul.1) α' ∧ α * α' = 1 ∧ α' * α = 1 ∧
      ∀ w ∈ W, colIdentity D.L ℂ (α (t ∘ (I • comapIdentity y))) w ∈ W := by
  have := submatrixEqMul.isKillingDistinct
  let ψ : FlipCondition D.n ℂ →* Module.End ℂ (G D.L ℂ) := (Matrix.toLinAlgEquiv' (R := ℂ)).toMonoidHom.comp (t : ℂ →+* ℂ).mapMatrix.toMonoidHom
  have k : ∀ x ∈ integralBound U, ad D.L ℂ x ^ 3 = 0 →
      submonoidInProof_4 (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : subringInProof_5 D.n ℂ) (constantCoeffEqAdd submatrixEqMul.1) (ψ (toFunInvFun_2 (ad D.L ℂ x))) := fun Z p q => by
    have q' : ad D.L ℂ (t ∘ Z) ^ 3 = 0 := (congrArg (· ^ 3) (algebraMapIdentity_2 (t : ℂ →+* ℂ) Z)).symm.trans
      ((map_pow (t : ℂ →+* ℂ).mapMatrix _ 3).symm.trans (by rw [q, map_zero]))
    have e : ∀ z, ψ (toFunInvFun_2 (ad D.L ℂ Z)) z = toFunInvFun_2 (ad D.L ℂ (t ∘ Z)) *ᵥ z := fun z => congrArg (· *ᵥ z)
      (show (t : ℂ →+* ℂ).mapMatrix _ = _ by
        rw [toFunInvFun_2, toFunInvFun_2, map_add, map_add, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul _),
          Matrix.map_pow, algebraMapIdentity_2, map_inv₀, map_ofNat]; rfl)
    refine s.withLpEqStar (mulBoundInProof_3.le (integralBoundMembership_5 t p)) (fun z : MatrixMvPolynomialCondition D.n ℂ => ?_) (fun z : MatrixMvPolynomialCondition D.n ℂ => (e z).trans ?_) fun u v => ?_
    · have := congrArg (· *ᵥ z) q'
      simp only [pow_three, ← mulVec_mulVec, zero_mulVec] at this
      exact this
    · rw [toFunInvFun_2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]; rfl
    · rw [e, e, e]; exact (powThreeMulVecMulVec q').colIdentity u v
  obtain ⟨g', e, o, i1Impl, i2Impl⟩ := List.prod_induction (fun A => ∃ A', A * A' = 1 ∧ MvPolynomialIsHomogeneousCondition D.L A ∧
    submonoidInProof_4 (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : subringInProof_5 D.n ℂ) (constantCoeffEqAdd submatrixEqMul.1) (ψ A) ∧
    submonoidInProof_4 (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : subringInProof_5 D.n ℂ) (constantCoeffEqAdd submatrixEqMul.1) (ψ A'))
    (fun A B ⟨A', e, o, p, q⟩ ⟨B', e', o', p', q'⟩ => ⟨B' * A', by rw [mul_assoc, ← mul_assoc B, e', one_mul, e], o.mul o',
      map_mul ψ A B ▸ p.mul s.valuationStrictBound p', map_mul ψ B' A' ▸ q'.mul s.valuationStrictBound q⟩)
    ⟨1, mul_one _, fun x => by simp, map_one ψ ▸ submonoidInProof_4.ackMembership, map_one ψ ▸ submonoidInProof_4.ackMembership⟩ fun A u => by
      obtain ⟨Z, p, q, rfl⟩ := l1 A u
      exact ⟨_, mulEqOne_20 q, powThreeMulVecMulVec q, k Z p q, matrixMapNegEq (L := D.L) Z ▸ k _ (neg_mem p) (by rw [matrixMapNegEq, neg_pow, q, mul_zero])⟩
  refine ⟨_, _, i1Impl, i2Impl, by rw [← map_mul, e, map_one], by rw [← map_mul, mul_eq_one_comm.1 e, map_one], fun z p => ?_⟩
  have := l2Impl _ ((subIsSymm t z).symm ▸ p)
  rw [inv_eq_right_inv e, homogeneousComponentEqBind, ← matrixMapSmulEq, ← o.singleIdentity_3 e, ← colIdentity, colIdentityVecMulTransposeEq, subIsSymm] at this
  exact Set.mem_of_eq_of_mem (congrArg (colIdentity D.L ℂ · z) (mapMatrixIdentity (t : ℂ →+* ℂ) _ _).symm) this
set_option maxHeartbeats 800000 in
theorem linearIndependentIdentity (fx : NumberFieldSubringCondition) (pairIdentity : ∀ c : ℂ, (∀ σ : valuationSubringArithmeticAction, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) {𝔢 : CoeffConstantZeroCondition D.n} (d : ProjectiveVarietiesCondition_5 y U 𝔢)
    (m : D.subDep y = zzImpl y ⊔ D.aevalEqPolynomial (D.subDep y)) (ke : SubColIdentityCondition D.L (integralBound 𝔢)) (isUnitDet_3 : SubColIdentityCondition D.L (integralBound U)) (h : subfieldInProof_2 y U ρ τ i) {H : subringInProof_5 D.n ℂ}
    (h1 : Lie.Sub D.L H) (h2 : H ≤ integralBound (D.subDep y))
    (rk : ∀ x ∈ 𝔢, comapIdentity (isAdicCompleteIdeal x) ∈ Submodule.span ℂ {b | ∃ ω ∈ PureShimura.W.TrdegOverCondition_2 D, ∃ a ∈ H, b = ω.map (Rat.castHom ℂ) *ᵥ a})
    (ht : ∀ W ≤ integralBound (D.aevalEqPolynomial (D.subDep y)), (∀ a ∈ H, ∀ w ∈ W, ad D.L ℂ a *ᵥ w ∈ W) → ∀ t : valuationSubringArithmeticAction, ∃ l : List (FlipCondition D.n ℂ),
      (∀ A ∈ l, ∃ Z ∈ integralBound (D.subDep y), ad D.L ℂ Z ^ 3 = 0 ∧ A = D.e2 Z) ∧
        ∀ w, t ∘ w ∈ W → t ∘ ((l.prod * homogeneousComponentEqBind D.L (comapIdentity y) * l.prod⁻¹) *ᵥ w) ∈ W)
    (ar : ∀ (N : Submodule ℂ (matrixSymplecticGroup g ℂ)) (B : Subalgebra ℂ (matrixSymplecticGroup g ℂ)), 1 ∈ N → (∀ a ∈ N, ∀ b ∈ N, a * b - b * a ∈ N) →
      (∀ t : valuationSubringArithmeticAction, ∀ a ∈ N, a.map t ∈ N) → (ofRealIdentity τ).map ofReal ∈ N → (∀ Λ ∈ N, ∀ x ∈ H,
        (∀ z ∈ integralBound U, Λ * matrixInProof_30 ρ ℂ z - matrixInProof_30 ρ ℂ z * Λ = matrixInProof_30 ρ ℂ (ad D.L ℂ x *ᵥ z)) → Λ ∈ B) → ∀ x ∈ integralBound U, matrixInProof_30 ρ ℂ x ∈ B) :
    ∀ 𝔰, 𝔰 = integralBound (D.aevalEqPolynomial (D.subDep y)) ⊓ (H ⊔ integralBound (zzImpl y)) → SubColIdentityCondition D.L 𝔰 ∧ 𝔰 ≤ H ∧
      (∀ a, CommuteIsHomogeneousCondition D.L a (integralBound (zzImpl y) ⊔ integralBound 𝔢 ⊔ 𝔰) → CommuteIsHomogeneousCondition D.L a (integralBound U)) ∧ ∀ m (σ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] FlipCondition m ℂ), subMembershipSubalgebra y U σ →
        ∀ x ∈ integralBound U, σ x ∈ Algebra.adjoin ℂ (σ '' ↑(integralBound U ⊓ (𝔰 ⊔ integralBound 𝔢))) := by
  have hy := d.2.1.1.1
  have mulNotMemNonunits : U ≤ D.subDep y := (le_sup_right.trans d.2.2.1.le).trans (le_sup_right.trans m.ge)
  have zc : ∀ x ∈ zzImpl y, ∀ z ∈ D.subDep y, ad D.L ℚ z *ᵥ x = 0 := fun x u => cenIff.1 u.2
  have mulBoundInProof_3 : integralBound (D.subDep y) = integralBound (zzImpl y) ⊔ (integralBound 𝔢 ⊔ integralBound U) := by rw [← Ab.integralBoundIdentity_2, ← Ab.integralBoundIdentity_2, d.2.2.1, ← m]
  obtain ⟨w, w1Impl, a₀, a1, e0⟩ := Submodule.mem_sup.1 (show y ∈ submoduleInProof_2 (zzImpl y ⊔ 𝔢) ⊔ submoduleInProof_2 U by
    rw [← submoduleIdentity_9, sup_assoc, d.2.2.1, ← m]; exact (subDep_2 hy).2.2)
  rw [← d.2.2.1, Ab.integralBoundIdentity_2] at ht ⊢
  rintro _ rfl
  have submatrixEqMul := submoduleSubgroup_4 isUnitDet_3
  have := submatrixEqMul.isKillingDistinct
  have s : mvPolynomialInProof_2 (𝔤 := G D.L ℂ) (integralBound (zzImpl y)) (integralBound 𝔢) H (constantCoeffEqAdd submatrixEqMul.1) := ⟨fun a p b q => integralBoundEqZero_4 zc a p b (mulBoundInProof_3.ge q),
    integralBoundEqZero_4 fun x u z v => cenIff.1 (d.2.2.2.1 u) z v, submoduleSubgroup_4 ke, h1, h2.trans mulBoundInProof_3.le⟩
  have hom := integralBoundEqMatrix_3 fun x a => (h.re.2.2.2.1 x a).2
  have inj := Ab.injOnMatrix h.re.2.2.1
  have a2 : ∀ (t : valuationSubringArithmeticAction) (r : ℂ), t ∘ (r • comapIdentity a₀) ∈ integralBound U := fun t r => integralBoundMembership_5 t (Submodule.smul_mem _ r (comapIdentityMemIntegralBound.2 a1))
  have w2Impl : ∀ (t : valuationSubringArithmeticAction) (r : ℂ), t ∘ (r • comapIdentity w) ∈ integralBound (zzImpl y) ⊔ integralBound 𝔢 ∧ t ∘ (r • comapIdentity y) = t ∘ (r • comapIdentity w) + t ∘ (r • comapIdentity a₀) := fun t r =>
    ⟨Ab.integralBoundIdentity_2.le (integralBoundMembership_5 t (Submodule.smul_mem _ r (comapIdentityMemIntegralBound.2 w1Impl))), funext fun j => by simp [← congrFun e0 j, comapIdentity, mul_add]⟩
  have key : ∀ (t : valuationSubringArithmeticAction) (r : ℂ), ∀ x ∈ integralBound U, ad D.L ℂ (t ∘ (r • comapIdentity y)) *ᵥ x = ad D.L ℂ (t ∘ (r • comapIdentity a₀)) *ᵥ x := fun t r x p =>
    (congrArg (ad D.L ℂ · *ᵥ x) (w2Impl t r).2).trans (s.toSubmoduleInProof.eq (w2Impl t r).1 p _)
  have sc : ∀ (t : valuationSubringArithmeticAction) (r : ℂ), t ∘ (r • comapIdentity a₀) = t (r * -I) • t ∘ (I • comapIdentity a₀) := fun t r => funext fun j =>
    (congrArg t (show r * _ = r * -I * (I * _) by linear_combination r * comapIdentity a₀ j * I_mul_I)).trans (map_mul t _ _)
  let a : valuationSubringArithmeticAction → constantCoeffEqAdd submatrixEqMul.1 := fun t => ⟨_, a2 t I⟩
  have mapDomainEqDegree : ∀ t : valuationSubringArithmeticAction, ∀ x (p : x ∈ integralBound U), D.natDegreeNeEval_2 y *ᵥ x = x ∨ D.pm y *ᵥ x = x ↔ ⁅a t, (⟨_, integralBoundMembership_5 t p⟩ : constantCoeffEqAdd submatrixEqMul.1)⁆ = ⟨_, integralBoundMembership_5 t p⟩ ∨
      ⁅a t, (⟨_, integralBoundMembership_5 t p⟩ : constantCoeffEqAdd submatrixEqMul.1)⁆ = -⟨_, integralBoundMembership_5 t p⟩ := fun t x p => by
    have e := (colIdentityVecMulTransposeEq t _ _).trans (key t I _ (integralBoundMembership_5 t p))
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact (addLeN hy).trans (or_congr (t.injective.comp_left.eq_iff.symm.trans e.congr_left)
      (t.injective.comp_left.eq_iff.symm.trans (Eq.congr e (funext fun _ => map_neg t _))))
  have sp : ∀ m (σ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] FlipCondition m ℂ) (p : subMembershipSubalgebra y U σ), InjInjectivePadicValNatData (Set.range a) (varLocalHeight submatrixEqMul.1 σ fun x u => (p x u).1) :=
    fun m σ p => Set.forall_mem_range.2 fun t x e => by
      obtain ⟨x, u, rfl⟩ : ∃ x', ∃ u : x' ∈ integralBound U, x = ⟨_, integralBoundMembership_5 t u⟩ := ⟨_, integralBoundMembership_5 t.symm x.2, Subtype.ext (subIsSymm t _).symm⟩
      exact (p x u).2 ((mapDomainEqDegree t x u).2 e) t
  let c : valuationSubringArithmeticAction → matrixSymplecticGroup g ℂ := fun t => (ofRealIdentity τ).map ((t : ℂ →+* ℂ).comp ofRealHom) - matrixInProof_30 ρ ℂ (t ∘ ((2 : ℂ) • comapIdentity a₀))
  have c1 : ∀ t : valuationSubringArithmeticAction, c t ∈ Algebra.adjoin ℂ {matrixInProof_30 ρ ℂ (t ∘ (I • comapIdentity a₀)), i.map Rat.cast} := fun t => by
    have k : ∀ r : ℂ, matrixInProof_30 ρ ℂ (t ∘ (r • comapIdentity a₀)) ∈ Algebra.adjoin ℂ {matrixInProof_30 ρ ℂ (t ∘ (I • comapIdentity a₀)), i.map Rat.cast} := fun r => by
      rw [sc t r, map_smul]; exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_insert _ _)) _
    refine sub_mem (kMembership _ ?_ (h.ofRealIdentity a₀ a1 (sub_eq_of_eq_add e0.symm ▸ submoduleIff_2.2 (sup_le
      (fun x u => cenIff.2 fun z v => zc x u z (mulNotMemNonunits v)) d.2.2.2.1) w1Impl))) (k 2)
    rintro _ (rfl | rfl)
    · exact Set.mem_of_eq_of_mem ((matrixIdentity_455 _ ρ a₀).trans (by rw [one_smul]; rfl)) (k 1)
    · exact Algebra.subset_adjoin (Or.inr (Matrix.ext fun _ _ => map_ratCast ((t : ℂ →+* ℂ).comp ofRealHom) _))
  have c2 : ∀ t, ∀ x ∈ integralBound U, Commute (matrixInProof_30 ρ ℂ x) (c t) := fun t x p => by
    have := matrixIdentity_753 ((t : ℂ →+* ℂ).comp ofRealHom) (w := (2 : ℝ) • y) (fun x p => (Ab.addIdentity_244 h.re (submoduleMembership p)).trans (by
      rw [matrixMapSmulEq, smul_mulVec, map_smul]; rfl)) x p
    rw [show _ ∘ ((2 : ℝ) • y) = t ∘ ((2 : ℂ) • comapIdentity y) from funext fun _ => congrArg t (by simp [comapIdentity]), key t 2 x p,
      hom _ (a2 t 2) x p] at this
    change _ * (_ - _) = (_ - _) * _
    linear_combination (norm := noncomm_ring) -this
  have isAdicCompleteIdeal_2 : ∀ x ∈ integralBound U, ∀ p ∈ Algebra.adjoin ℂ (Set.range c), Commute (matrixInProof_30 ρ ℂ x) p := fun x u p v =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute v (Set.forall_mem_range.2 fun t => c2 t x u)
  have cBImpl : ∀ p ∈ Algebra.adjoin ℂ (Set.range c), ∀ q ∈ Algebra.adjoin ℂ (Set.range c), Commute p q := fun p u q v =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute v (Set.forall_mem_range.2 fun t =>
      Algebra.commute_of_mem_adjoin_of_forall_mem_commute (c1 t) (by
        rintro _ (rfl | rfl)
        · exact (isAdicCompleteIdeal_2 _ (a2 t I) p u).symm
        · exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute u (Set.forall_mem_range.2 fun t =>
            Algebra.commute_of_mem_adjoin_of_forall_mem_commute (c1 t) (by
              rintro _ (rfl | rfl)
              exacts [castEqMatrix_2 h _ (a2 t I), Commute.refl _]))).symm))
  refine And.elim (fun r1 r => ?_) (sMemEval fx s ((integralBoundLeLinearMap rk).trans (Submodule.span_le.2 fun _ ⟨ω, o, b, u, e⟩ =>
    Submodule.subset_span (M := G D.L ℂ) ⟨(ω.map (Rat.castHom ℂ)).mulVecLin, b, u, castHomIdentity_5 o, e⟩)) (μ := fun t : valuationSubringArithmeticAction => t ∘ (I • comapIdentity y)) (a := a)
    (R := varLocalHeight submatrixEqMul.1 _ hom) (fun x z e => Subtype.ext (inj x.2 z.2 e)) (c := c)
    (fun t => ⟨Set.mem_of_eq_of_mem (sub_eq_of_eq_add (w2Impl t I).2) (w2Impl t I).1, expIdentity hy t⟩) (fun t => (ht _ inf_le_left
      (fun a p b q => (s.mvPowerSeriesDvdDiagonal a (le_sup_left (a := H) p) b q).1) t).elim fun _ l => mvPolynomialEqRange submatrixEqMul s mulBoundInProof_3 t l.1 l.2)
    (fun t => ⟨c1 t, fun x => (c2 t _ x.2).symm⟩) (fun x => castEqMatrix_2 h _ x.2) (fun x => ar ((integralBound U).map (matrixInProof_30 ρ ℂ) ⊔
      (Algebra.adjoin ℂ (Set.range c)).toSubmodule) _ (Submodule.mem_sup_right (one_mem (Algebra.adjoin ℂ _))) (fun p u₀ q v₀ => ?_)
        (fun t p u₀ => ?_) ?_ (fun Λ u₀ z v e => ?_) _ x.2) (fun m σ p x q => ?_)
    (d.2.2.2.2.imp fun m ⟨σ, p, q⟩ => ⟨_, sp m σ p, fun x z e => Subtype.ext (q x.2 z.2 e)⟩) (fun W l b k x p => ?_)
    ⟨matrixInProof_14 D.L ℂ, fun {x y} => mulIdentity_3 x y⟩ fun x p q => yEqZero_7 (U := zzImpl y ⊔ 𝔢) hy (fun b u => comapIdentityMemIntegralBound.1 (comapIdentityIdentity_8 (L := D.L) y b ▸ Ab.integralBoundIdentity_2.ge
      (s.idealMvPolynomial.sup₂ s.toSubmoduleInProof_2 _ (mulBoundInProof_3.le (comapIdentityMemIntegralBound.2 (subDep_2 hy).2.2)) _ (Ab.integralBoundIdentity_2.le (comapIdentityMemIntegralBound.2 u))))) x (fun b u => p b (Ab.integralBoundIdentity_2.le u))
        fun z u => q z fun b v => u b (Ab.integralBoundIdentity_2.ge v))
  · exact ⟨eqBotIffNegMem ⟨fun a p b q => (s.mvPowerSeriesDvdDiagonal a p.2 b q).1, r1⟩, r.1, r.2.1, fun m σ p x u => Algebra.adjoin_mono
      (by rintro _ ⟨z, v, rfl⟩; exact ⟨z.1, ⟨z.2, v⟩, rfl⟩) (r.2.2 m _ (sp m σ p) ⟨x, u⟩)⟩
  · obtain ⟨_, ⟨x, u, rfl⟩, p, u', rfl⟩ := Submodule.mem_sup.1 u₀
    obtain ⟨_, ⟨z, v, rfl⟩, q, v', rfl⟩ := Submodule.mem_sup.1 v₀
    refine Submodule.mem_sup_left ⟨_, submatrixEqMul.1 x u z v, (hom x u z v).trans ?_⟩
    linear_combination (norm := noncomm_ring) (isAdicCompleteIdeal_2 z v p u').eq - (isAdicCompleteIdeal_2 x u q v').eq - (cBImpl p u' q v').eq
  · obtain ⟨_, ⟨x, u, rfl⟩, p, u', rfl⟩ := Submodule.mem_sup.1 u₀
    refine Set.mem_of_eq_of_mem (map_add (t : ℂ →+* ℂ).mapMatrix _ _) (Submodule.add_mem_sup ⟨_, integralBoundMembership_5 t u, (matrixIdentity_455 (t : ℂ →+* ℂ) ρ x).symm⟩
      (kMembership (t : ℂ →+* ℂ) (B := Algebra.adjoin ℂ (Set.range c)) (Set.forall_mem_range.2 fun t' => Algebra.subset_adjoin ⟨t'.trans t, ?_⟩) u'))
    exact (congrArg (_ - ·) (matrixIdentity_455 (t : ℂ →+* ℂ) ρ _).symm).trans (map_sub (t : ℂ →+* ℂ).mapMatrix _ _).symm
  · exact Set.mem_of_eq_of_mem (add_sub_cancel _ _).symm (Submodule.add_mem_sup ⟨_, a2 1 2, rfl⟩ (Algebra.subset_adjoin ⟨1, rfl⟩))
  · obtain ⟨_, ⟨x, u, rfl⟩, p, u', rfl⟩ := Submodule.mem_sup.1 u₀
    obtain ⟨b, o, q, o', rfl⟩ := Submodule.mem_sup.1 ((sup_assoc (integralBound (zzImpl y)) _ _).ge (mulBoundInProof_3.le (h2 v)))
    have k : ∀ z ∈ integralBound U, ad D.L ℂ (x - q) *ᵥ z = 0 := fun z r => by
      rw [subIdentity, sub_mulVec, sub_eq_zero]
      refine inj (submatrixEqMul.1 x u z r) (submatrixEqMul.1 q o' z r) ((hom x u z r).trans (.trans ?_ ((e z r).trans (congrArg _ (s.toSubmoduleInProof.eq o r q)))))
      linear_combination (norm := noncomm_ring) (isAdicCompleteIdeal_2 z r p u').eq
    obtain rfl := sub_eq_zero.1 (submatrixEqMul.2 _ (sub_mem u o') fun z r => by rw [k z r, mulVec_zero])
    exact add_mem (Algebra.subset_adjoin (Or.inl ⟨⟨x, u⟩, s.toh (le_sup_left (a := H) v) u
      (Set.mem_of_eq_of_mem (add_sub_cancel_right b x) o), rfl⟩)) (Algebra.adjoin_mono Set.subset_union_right u')
  · obtain ⟨σ', e⟩ := LinearMap.exists_extend (p := integralBound U) σ.toLinearMap
    replace e : ∀ x : constantCoeffEqAdd submatrixEqMul.1, σ' x.1 = σ x := LinearMap.congr_fun e
    refine e x ▸ Algebra.adjoin_mono ?_ (adjoinMembership_19 h (S := Subtype.val '' (s.prodMemF : Set (constantCoeffEqAdd submatrixEqMul.1))) (fun x u => ⟨fun z v => ?_, fun o t => ?_⟩)
      (fun _ ⟨z, _, r⟩ => r ▸ z.2) x.2 (Set.image_comp _ _ _ ▸ q))
    · rintro _ ⟨_, ⟨z, v, rfl⟩, rfl⟩
      exact ⟨z, v, (e z).symm⟩
    · rw [e ⟨x, u⟩, e ⟨z, v⟩]; exact (e ⁅⟨x, u⟩, ⟨z, v⟩⁆).trans (σ.map_lie _ _)
    · exact (congrArg (· ^ 2) (e ⟨_, integralBoundMembership_5 t u⟩)).trans (p _ ⟨t, rfl⟩ _ ((mapDomainEqDegree t x u).1 o))
  · have auxTerm := fun {x} => Submodule.mem_iInf (x := x) fun t : valuationSubringArithmeticAction => isPullbackSpec (κ := Fin D.n) (t : ℂ →+* ℂ) W
    refine auxTerm.1 (atomMemTight pairIdentity d.2.1 (fun u p v q => auxTerm.2 fun t => xMembership_37 (colIdentityVecMulTransposeEq t u v) (b _ (l (auxTerm.1 p t)) _ (auxTerm.1 q t)))
      (fun t' u p => auxTerm.2 fun t => xMembership_37 (z := t'.trans t ∘ u) rfl (auxTerm.1 p (t'.trans t))) (fun u p => auxTerm.2 fun t => ?_) p) 1
    have r := integralBoundMembership_5 t (comapIdentityMemIntegralBound.2 (neg_mem (wMembership d.2.1.1.2.2 u p.1)))
    refine xMembership_37 (.trans ?_ (key t 1 _ r)) (b.symm _ (Set.mem_of_eq_of_mem (sc t 1) (W.smul_mem _ (k t))) _ r)
    rw [one_smul, ← colIdentity, ← colIdentityVecMulTransposeEq, ← comapIdentityIdentity_8, mulVec_neg, mulVecLinApplyMulVecMulVecEq hy p.2, neg_neg]; rfl

end PureShimura.BinaryPolynomialImpl.subgroupInProof_3
