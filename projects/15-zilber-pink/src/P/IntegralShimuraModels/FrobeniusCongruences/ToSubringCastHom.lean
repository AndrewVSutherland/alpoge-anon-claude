import P.IntegralShimuraModels.FrobeniusCongruences.ToPermHomSubgroupOf

set_option autoImplicit false
noncomputable section
namespace PureShimura.NumberFieldValuationCondition_2.X
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions PureShimura.HeckeFrobenius PureShimura.L PureShimura.FrobeniusCongruences.addSubgroupLam
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv DimFinrankCondition isAlgebraicIff idealEqFinrank)

variable {D : Dt} {𝔱 : CoeffConstantZeroCondition D.n} (ρ : SubmoduleMatrixCondition D 𝔱) {p d M : ℕ} {v : valuationSubringInProof p} {β δ η : FlipCondition D.n ℚ}
theorem castHomIdentity_5 (x : MatrixMvPolynomialCondition D.n ℂ) : ρ.ω.map Int.cast * ad D.L ℂ x = ad D.L ℂ x * ρ.ω.map Int.cast := by
  simp only [ad, Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have := congrArg (Int.castRingHom ℂ).mapMatrix (ρ.cenImpl.2.1 (Pi.single j 1))
  rw [map_mul, map_mul, show ad D.L ℤ (Pi.single j 1) = D.L.c j by ext; simp [ad, Pi.single_apply]] at this
  exact this
theorem powIdentity_145 {A : FlipCondition D.n ℂ} {x : MatrixMvPolynomialCondition D.n ℂ} {l : ℂ} (h : A *ᵥ x = l • x) (m : ℕ) : (A ^ m) *ᵥ x = l ^ m • x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
theorem all {ι : Type} (e : Module.Basis ι ℂ (MatrixMvPolynomialCondition D.n ℂ)) (A : FlipCondition D.n ℂ) (W : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ)) (h : ∀ j, A *ᵥ e j ∈ W) (z) :
    A *ᵥ z ∈ W := (Submodule.span_le (p := W.comap A.mulVecLin)).2 (Set.range_subset_iff.2 h) (e.mem_span z)
theorem comapIdentityIdentity_44 (α : FlipCondition D.n ℚ) (x) : comapIdentity (isAdicCompleteIdeal (α *ᵥ x)) = idealEqFinrank α *ᵥ comapIdentity (isAdicCompleteIdeal x) := (congrArg comapIdentity (matrixIdentity_8 α x)).symm.trans (comapIdentityIdentity_7 α _)
theorem matrixCastMulEq_6 (t : ℚ) (x : FlipCondition D.n ℚ) : idealEqFinrank (t • x) = (t : ℂ) • idealEqFinrank x := Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem triImpl {f : Fin 3 → ℂ} (h : f 1 = 1) (h' : f 0 * f 2 = 1) {a b} (n : a ≠ b) (e : f a = f b) (c) : f c ^ 2 = 1 := by
  have : f 0 = f 2 := by fin_cases a <;> fin_cases b <;> simp_all [eq_comm (a := (1 : ℂ))]
  fin_cases c <;> simp_all [pow_two]
theorem toSubringInProof_7 (hp : p.Prime) (c : d.Coprime p) (h : DenEqvCondition D D (d * p) β) : ColDetAbsoluteValueColData v.V.toSubring ((p : ℂ) • idealEqFinrank β) := by
  have := (addIffCast h).smul (valuationNatCastDvdNatCastMem (v := v) hp c).2
  rwa [Nat.cast_mul, mul_smul, inv_smul_smul₀ (valuationNatCastDvdNatCastMem (v := v) hp c).1] at this
theorem mulIdentity_490 (hk : DenEqvCondition D D d δ) (f : ∀ a ∈ 𝔱, δ *ᵥ a = a) : ∃ x : _ → ℂ, (∀ j, idealEqFinrank δ *ᵥ ρ.e j = x j • ρ.e j) ∧
    ∀ τ, x (τ, 1) = 1 ∧ x (τ, 0) * x (τ, 2) = 1 := by
  have o : ∀ τ, idealEqFinrank δ *ᵥ ρ.e (τ, 1) = ρ.e (τ, 1) := fun τ => (Submodule.span_le (p := LinearMap.eqLocus (idealEqFinrank δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (comapIdentityIdentity_44 δ a).symm.trans (by rw [f a m]; rfl)) (ρ.tor τ)
  choose x hx using valuationSubringArithmeticAction.existsEqOrNeOneSmul ρ.wt (matrixSingle_2 hk) o
  refine ⟨x, hx, fun τ => ⟨smul_left_injective ℂ (ρ.e.ne_zero _) (((hx _).symm.trans (o τ)).trans (one_smul _ _).symm), ?_⟩⟩
  obtain ⟨⟨s, c⟩, n⟩ : ∃ b, ρ.e (τ, 0) ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ ρ.e b ≠ 0 := by_contra fun z => ρ.e.ne_zero (τ, 0)
    (eq_zero_of_vecMul_eq_zero (detNeZero D.mem) (dotProduct_eq_zero _ fun y => by
      rw [← dotProduct_mulVec, ← ρ.e.sum_repr y]; simp only [mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul,
        fun b => not_not.1 (not_exists.1 z b), smul_zero, Finset.sum_const_zero]))
  have k := vecMulTransposeDotProductMulVecEq (L := D.L) (ρ.e (τ, 1)) (ρ.e (τ, 0)) (ρ.e (s, c))
  rw [ρ.wt, ρ.wt, smul_dotProduct, mulVec_smul, dotProduct_smul, ← neg_smul] at k
  have k := mul_right_cancel₀ n k
  obtain ⟨rfl, rfl⟩ : τ = s ∧ c = 2 := by
    by_cases e : τ = s
    · refine ⟨e, Fin.ext (Nat.cast_injective (R := ℂ) ?_)⟩
      rw [ite_eq_left rfl, ite_eq_left e] at k
      simp only [Fin.val_zero, Nat.cast_zero, Fin.val_two, Nat.cast_ofNat] at k ⊢
      linear_combination -k
    · simp [e] at k
  have := congrArg (fun X => ρ.e (τ, 0) ⬝ᵥ X *ᵥ ρ.e (τ, 2)) ((matrixSingle_2 hk).isKillingDistinct (mulEqOne_7 hk))
  simp only [← mulVec_mulVec] at this
  rw [dotProduct_mulVec, vecMul_transpose, hx, hx, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul] at this
  exact mul_right_cancel₀ n (this.trans (one_mul _).symm)
theorem valuationIdentity_60 {σ} {x : _ → ℂ} (h : DimFinrankCondition v 𝔱 M (ρ.e (σ, 1)) δ) (e : ∀ j, idealEqFinrank δ *ᵥ ρ.e j = x j • ρ.e j) (j) :
    v.V.valuation (x j) = v.V.valuation p ^ (if σ = j.1 then 1 - (j.2.1 : ℤ) else 0) :=
  h.2.2.2 _ _ _ (ρ.e.ne_zero j) ((ρ.wt σ j).trans (by split_ifs <;> simp)) (e j)
theorem powNeOne {σ} {x : _ → ℂ} (h : DimFinrankCondition v 𝔱 M (ρ.e (σ, 1)) δ) (e : ∀ j, idealEqFinrank δ *ᵥ ρ.e j = x j • ρ.e j) {N : ℕ} (o : 0 < N)
    {c : Fin 3} (n : c ≠ 1) : x (σ, c) ^ N ≠ 1 := fun z => by
  have := congrArg v.V.valuation z
  rw [map_pow, map_one, pow_eq_one_iff_of_nonneg zero_le o.ne', valuationIdentity_60 ρ h e, ite_eq_left rfl, zpow_eq_one_iff_right₀ zero_le v.lt.ne] at this
  exact n (Fin.ext (by simp only [Fin.val_one] at this ⊢; omega))
theorem submoduleSpanMono (σ) : Cc 𝔱 (ρ.e (σ, 1)) := ⟨Submodule.span_mono (by rintro _ ⟨a, m, rfl⟩; exact ⟨_, submoduleMembership m, rfl⟩) (ρ.tor σ), fun x l n e =>
  by_contra fun z => n (ρ.e.repr.injective (Finsupp.ext fun j => (valuationSubringArithmeticAction.reprEqZero ρ.e (ρ.wt σ) e fun q => z
    ⟨if σ = j.1 then 1 - (j.2.1 : ℤ) else 0, q.symm.trans (by split_ifs <;> simp)⟩).trans (by simp)))⟩
theorem castSubMulVec (tiImpl : D.valuationPrimes ⊤ D.y₀) {ι : Type} (g : ι → FlipCondition D.n ℚ) (x : ι → _ → ℂ) (e : ∀ i j, idealEqFinrank (g i) *ᵥ ρ.e j = x i j • ρ.e j)
    (n : ∀ j, ∃ i, ∀ c, c ≠ 1 → x i (ρ.J j, c) ≠ 1) (τ) (h : ∀ i c, x i (τ, c) = 1) : False := by
  let Ω : FlipCondition D.n ℂ := ρ.ω.map Int.cast - ρ.a τ • 1
  have eΩ : ∀ j, Ω *ᵥ ρ.e j = (ρ.a j.1 - ρ.a τ) • ρ.e j := fun j => by
    rw [sub_mulVec, ρ.cenImpl.2.2, smul_mulVec, one_mulVec, sub_smul]
  have e' : ∀ i j, (idealEqFinrank (g i) - 1) *ᵥ ρ.e j = (x i j - 1) • ρ.e j := fun i j => by rw [sub_mulVec, e, one_mulVec, sub_smul, one_smul]
  let R := LinearMap.range Ω.mulVecLin
  let U : CoeffConstantZeroCondition D.n := (R.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _)
  have c : ∀ y : MatrixMvPolynomialCondition D.n ℚ, comapIdentity (isAdicCompleteIdeal y) = Rat.castHom ℂ ∘ y := fun y => funext fun _ => Complex.ofReal_ratCast _
  have u : ∀ y, y ∈ U ↔ comapIdentity (isAdicCompleteIdeal y) ∈ R := fun y => c y ▸ Iff.rfl
  have b : ∀ j, Pi.basisFun ℂ _ j = comapIdentity (isAdicCompleteIdeal (Pi.single j 1 : MatrixMvPolynomialCondition D.n ℚ)) := fun j => funext fun a => by
    simp [c, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
  have s : ∀ i z, (idealEqFinrank (g i) - 1) *ᵥ z ∈ integralBound U := fun i => all (Pi.basisFun ℂ _) _ _ fun j => by
    have q : idealEqFinrank (g i - 1) = idealEqFinrank (g i) - 1 := (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans (congrArg _ singleIdentity_4)
    rw [b, ← q, ← comapIdentityIdentity_44]
    refine Submodule.subset_span ⟨_, (u _).2 ?_, rfl⟩
    rw [comapIdentityIdentity_44, q]
    refine all ρ.e _ _ (fun ⟨σ, a⟩ => ?_) _
    rw [e']
    by_cases o : σ = τ
    · rw [o, h, sub_self, zero_smul]; exact zero_mem _
    · exact R.smul_mem _ ((R.smul_mem_iff (sub_ne_zero.2 (ρ.cenImpl.1.ne o))).1 ⟨_, eΩ (σ, a)⟩)
  have t := tiImpl.2 U (fun y _ y' m => (u _).2 (by
    obtain ⟨z, f⟩ := (u _).1 m
    refine ⟨ad D.L ℂ (comapIdentity (isAdicCompleteIdeal y)) *ᵥ z, ?_⟩
    rw [comapIdentityIdentity_44, ← f, show idealEqFinrank (ad D.L ℚ y) = _ from algebraMapIdentity_2 (Rat.castHom ℂ) y, ← c, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      mulVec_mulVec, sub_mul, mul_sub, castHomIdentity_5, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])) (by
    rintro _ ⟨-, z, rfl⟩
    have := all ρ.e (ad D.L ℂ (Complex.I • comapIdentity D.y₀)) (integralBound U) (fun ⟨σ, a⟩ => by
      rw [ρ.subgroupZMod_3, sumIdentity_2, sum_mulVec]
      refine sum_mem fun j _ => ?_
      rw [ρ.wt]
      split_ifs with o
      · obtain ⟨i, n⟩ := n j
        obtain rfl : ρ.J j = σ := o
        by_cases q : a = 1
        · simp [q]
        · exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ (sub_ne_zero.2 (n a q))).1 (e' i _ ▸ s i _))
      · simp) (comapIdentity z)
    rw [matrixMapSmulEq, smul_mulVec, Submodule.smul_mem_iff _ Complex.I_ne_zero, comapIdentityEqOfRealHom, ← comapIdentityEqOfReal] at this
    exact toRMemSubmodule.2 fun φ => toCMemIntegralBound.1 this (φ ∘ₗ Complex.reLm.restrictScalars ℚ))
  obtain ⟨z, f⟩ := all (Pi.basisFun ℂ _) 1 R (fun j => by rw [one_mulVec, b]; exact (u _).1 (t trivial)) (ρ.e (τ, 0))
  simpa [show Ω *ᵥ z = _ from f] using valuationSubringArithmeticAction.mulEqDiagonal_2 ρ.e eΩ z (τ, 0)
theorem existsThreePosDvdRfl {S : Set (FlipCondition D.n ℚ)} (sp : ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ S) {A : FlipCondition D.n ℂ} {h : MatrixMvPolynomialCondition D.n ℂ}
    (f : ∀ s ∈ S, A *ᵥ idealEqFinrank s *ᵥ h = idealEqFinrank s *ᵥ h) (x : MatrixMvPolynomialCondition D.n ℂ) : A *ᵥ ad D.L ℂ x *ᵥ h = ad D.L ℂ x *ᵥ h := by
  have k : ∀ s ∈ Submodule.span ℚ S, A *ᵥ idealEqFinrank s *ᵥ h = idealEqFinrank s *ᵥ h := fun s m => by
    induction m using Submodule.span_induction with
    | mem x m => exact f x m
    | zero => simp
    | add x y _ _ a b => rw [show idealEqFinrank (x + y) = idealEqFinrank x + idealEqFinrank y from map_add (Rat.castHom ℂ).mapMatrix x y, add_mulVec, mulVec_add, a, b]
    | smul t x _ a => rw [matrixCastMulEq_6, smul_mulVec, mulVec_smul, a]
  simp only [ad, sum_mulVec, mulVec_sum, smul_mulVec, mulVec_smul]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  rw [← castIdentity, show isAlgebraicIff (D.L.c j) = ad D.L ℚ (Pi.single j 1) by simp [ad, Pi.single_apply]]
  exact k _ (sp _)
theorem aevalEqRange (hp : p.Prime) (c : M.Coprime p) {r : ℕ} (hr : r.Prime) (b : DenEqvCondition D D p β) (h : EqvCenCondition D r M η)
    (m : ColDetAbsoluteValueColData v.V.toSubring (idealEqFinrank (β * η * β⁻¹))) : EqvCenCondition D r M (β * η * β⁻¹) := by
  obtain ⟨⟨j, h⟩, k, A, e⟩ := h
  obtain ⟨-, b1Impl, -, -, ⟨B, b2Impl⟩, B', b3Impl⟩ := addIff_2.1 b
  obtain ⟨M0, Mi⟩ := valuationNatCastDvdNatCastMem (v := v) hp c
  have M1Impl : (M : ℚ) ≠ 0 := by exact_mod_cast M0
  obtain ⟨Z, z⟩ := bMemO (v := v) hp (α := (M : ℚ)⁻¹ • (r : ℚ) ^ k • (β * η * β⁻¹ - 1)) (fun x y => by
    simpa [one_apply, apply_ite (Rat.cast : ℚ → ℂ)] using ((m.intermediateFieldGt .ackMembership).smul (pow_mem (natCast_mem _ r) k)).smul Mi x y) 2 ⟨B * A * B', by
      rw [mulIdentity_7, mulIdentity_7, b2Impl, b3Impl, (eq_inv_smul_iff₀ M1Impl).2 e.symm]
      simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_one, b1Impl]
      module⟩
  have q : Eqv r M (β * η * β⁻¹) 1 := ⟨k, Z, by rw [z, smul_inv_smul₀ M1Impl]⟩
  obtain ⟨_, _, a⟩ := powIdentity_345 (matrixEqOne_5 ▸ q : Eqv r M _ (isAlgebraicIff 1))
  exact ⟨coprimeOneLeftSucc hr (mulApplyOfRealAdd (mulApplyOfRealAdd b h) (addIff b)) a, q⟩
def SubalgebraMatrixCondition_2 (v : valuationSubringInProof p) (σ : Fin ρ.r) (β : FlipCondition D.n ℚ) : Prop := (∃ d : ℕ, d.Coprime p ∧ DenEqvCondition D D (d * p) β) ∧
  ColDetAbsoluteValueColData v.V.toSubring ((ρ.ω.map Int.cast - ρ.a σ • 1) * idealEqFinrank β) ∧ ¬ ColDetAbsoluteValueColData v.V.toSubring (idealEqFinrank β)
variable (k : (isKillingDistinct D.L ℂ).det⁻¹ ∈ v.V)
include k
theorem detIdentity_3 (h : DenEqvCondition D D d β) (m : ColDetAbsoluteValueColData v.V.toSubring (idealEqFinrank β)) : ColDetAbsoluteValueColData v.V.toSubring (idealEqFinrank β⁻¹) :=
  toSubringInProof k (mulIdentity_83 h ▸ ColDetAbsoluteValueColData.mul (fun i j => m j i) intCastMemDet)
theorem toSubringInProof_5 (h : DenEqvCondition D D d β) (m : ∀ i, ColDetAbsoluteValueColData v.V.toSubring (idealEqFinrank β⁻¹ * idealEqFinrank (ad D.L ℚ (Pi.single i 1)) * idealEqFinrank β)) : ColDetAbsoluteValueColData v.V.toSubring (idealEqFinrank β) := by
  refine invEqRightInvAddIffEq h ▸ detIdentity_3 k (addIff h) (toSubringInProof k fun i j => ?_)
  have e := m j
  rw [show idealEqFinrank (ad D.L ℚ _) = _ from algebraMapIdentity_2 (Rat.castHom ℂ) _, ← (matrixSingle_2 (addIff h)).singleIdentity_3 (mulEqOne_15 h),
    show Rat.castHom ℂ ∘ Pi.single j 1 = Pi.single j 1 from funext fun a => by simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]] at e
  rw [show (isKillingDistinct D.L ℂ * idealEqFinrank β⁻¹) i j = Pi.single i 1 ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ idealEqFinrank β⁻¹ *ᵥ Pi.single j 1 by simp [mul_apply, mulVec, dotProduct, Pi.single_apply], traceIdentity]
  refine sum_mem fun y _ => (ColDetAbsoluteValueColData.ad fun z => ?_).mul e y y
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
open IsLocalRing in
theorem logLeFinrank (topEquivFin : ZModPrimeCondition) (c3Impl : PrimeZModCondition_9) {E E' : FlipCondition D.n ℂ} {t : Fin D.n ≃ Fin ρ.r × Fin 3} (i : E' * E = 1)
    (hCastEqDiagonal : ρ.ω.map Int.cast = E * diagonal ((fun j => ρ.a j.1) ∘ t) * E') (a : ColDetAbsoluteValueColData v.V.toSubring E) (a' : ColDetAbsoluteValueColData v.V.toSubring E')
    (u : ∀ σ τ, (ρ.a σ - ρ.a τ)⁻¹ ∈ v.V) (hp : p.Prime) (p2 : p ≠ 2) (σ) : ∃ (S : Finset (MatrixMvPolynomialCondition D.n (ZMod p))) (subalgebraInProof_5 : FlipCondition D.n ℚ → _ → Prop),
      S.card ≤ p + 1 ∧ (∀ β, SubalgebraMatrixCondition_2 ρ v σ β → ∃ s ∈ S, subalgebraInProof_5 β s) ∧ ∀ β β' s, subalgebraInProof_5 β s → subalgebraInProof_5 β' s → ColDetAbsoluteValueColData v.V.toSubring (idealEqFinrank (β⁻¹ * β')) := by
  classical
  have am : ∀ σ, ρ.a σ ∈ v.V := fun σ => by
    have : ρ.a (t (t.symm (σ, 0))).1 ∈ _ := (diagonalIff i a a').1 (hCastEqDiagonal ▸ castIdentity ρ.ω ▸ castInProof_12 ρ.ω) _
    rwa [t.apply_symm_apply] at this
  have l := v.lt
  have nu : ∀ {x : ℂ}, x ≠ 0 → x⁻¹ ∈ v.V → ¬ v.V.valuation x < 1 := fun n m h => by simpa [n] using smImpl m h
  have := Fact.mk hp
  have := charPIsLocalRing (v := v) hp
  let ι := ZMod.castHom (dvd_refl p) (ResidueField v.V)
  let a₀ := fun τ => (⟨_, am τ⟩ : v.V)
  let E₀ : FlipCondition D.n v.V := of fun x y => ⟨_, a x y⟩
  let E₁ : FlipCondition D.n v.V := of fun x y => ⟨_, a' x y⟩
  have inj := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := v.V.subtype) Subtype.val_injective
  have i₀ : E₁ * E₀ = 1 := inj (Matrix.map_mul.trans (i.trans (Matrix.map_one _ rfl rfl).symm))
  have e₀ : ρ.ω.map Int.cast = E₀ * diagonal (fun j => a₀ (t j).1) * E₁ := inj (hCastEqDiagonal.trans (by
    simp only [Matrix.map_mul, diagonal_map (map_zero _)]; rfl))
  have detBound : ∀ (R : Type) [CommRing R], (isKillingDistinct D.L R).det = (isKillingDistinct D.L ℤ).det := fun R _ => (Int.cast_det _).symm
  obtain ⟨W, w1Impl, w2Impl, submoduleExpSym⟩ := xMemW_4 ι (ω := ρ.ω.map Int.cast) (E := E₀.map (residue _)) (E' := E₁.map (residue _))
    (a := fun j => residue _ (a₀ (t j).1)) (residue _ (a₀ σ)) (by rw [← Matrix.map_mul, i₀, Matrix.map_one _ (map_zero _) (map_one _)])
    (by rw [← diagonal_map (map_zero _), ← Matrix.map_mul, ← Matrix.map_mul, ← e₀]; ext; simp)
    ((Fintype.card_le_of_injective (fun j => (t j.1).2) fun x y e => by
      have s : ∀ x : {j // residue _ (a₀ (t j).1) = residue _ (a₀ σ)}, (t x.1).1 = σ := fun x => by_contra fun n =>
        nu (sub_ne_zero.2 (ρ.cenImpl.1.ne n)) (u _ _) ((isLocalRingIffValuation (a₀ _ - a₀ σ)).1 (by rw [map_sub, x.2, sub_self]))
      exact Subtype.ext (t.injective (Prod.ext ((s x).trans (s y).symm) e))).trans_eq (Fintype.card_fin 3))
    (castIdentity_12 ρ _) (fun z => nu (detNeZero D.mem) k (by
      obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((detBound _).symm.trans z)
      rw [detBound, e, Int.cast_mul, Int.cast_natCast]; exact smImpl (intCast_mem _ m) l))
  obtain ⟨ln, S, s1, s2⟩ := c3Impl _ p _ W p2 matrixCastEq w1Impl w2Impl
  have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have matrixInProof_58 : ∀ {B B' : FlipCondition D.n ℤ} {β β'} {d d' : ℕ}, isAlgebraicIff B = ((d * p : ℕ) : ℚ) • β → isAlgebraicIff B' = ((d' * p : ℕ) : ℚ) • β' →
      isAlgebraicIff (Bᵀ * isKillingDistinct D.L ℤ * B') = (p ^ 2 : ℚ) • ((d * d' : ℕ) : ℚ) • (βᵀ * isKillingDistinct D.L ℚ * β') := fun {B B' β β' d d'} e e' => by
    rw [mulIdentity_7, mulIdentity_7, show isAlgebraicIff Bᵀ = (isAlgebraicIff B)ᵀ from rfl, e, e', transpose_smul, smul_mul_assoc, smul_mul_smul_comm, smul_smul]
    exact congrArg₂ _ (by push_cast; ring) rfl
  refine ⟨S, fun β s => ∃ d : ℕ, d.Coprime p ∧ DenEqvCondition D D (d * p) β ∧ ∃ B, isAlgebraicIff B = ((d * p : ℕ) : ℚ) • β ∧ expSym (p ^ 2) (Bᵀ * isKillingDistinct D.L ℤ * B) 0 ∧
    ∃ u : MatrixMvPolynomialCondition D.n (ZMod p), u ≠ 0 ∧ B.map Int.cast = vecMulVec s u, s1, fun β ⟨⟨d, co, b⟩, e, n⟩ => ?_, ?_⟩
  · obtain ⟨-, b1Impl, b2Impl, -, ⟨B, eB⟩, -⟩ := addIff_2.1 b
    have o : Bᵀ * isKillingDistinct D.L ℤ * B = (p : ℤ) ^ 2 • (d * d : ℤ) • isKillingDistinct D.L ℤ := injectiveInProof_5 (by
      rw [matrixInProof_58 eB eB, L.MvPolynomialIsHomogeneousCondition.isKillingDistinct b2Impl.1 b1Impl, matrixMapInjectiveEq, matrixMapInjectiveEq]; push_cast; rfl)
    let x := fun j i => (B i j : ZMod p)
    have x0 : ∀ j j', x j ⬝ᵥ isKillingDistinct D.L (ZMod p) *ᵥ x j' = 0 := fun j j' => by
      simpa [mul_apply, mulVec, dotProduct, isKillingDistinct, x, -zsmul_eq_mul] using
        congrArg (Int.cast : ℤ → ZMod p) (congrFun₂ ((mul_assoc Bᵀ _ B).symm.trans o :) j j')
    have eCImpl : B.map Int.cast = (p : ℂ) • (d : ℂ) • idealEqFinrank β := (castIdentity B).symm.trans (eB ▸ Matrix.ext fun _ _ => by simp [mul_assoc, mul_left_comm])
    have cardSubmodule : ∀ j, x j ∈ W := fun j => submoduleExpSym _ (funext fun y => by
      have := (isLocalRingIffValuation ((((ρ.ω * B) y j : ℤ) : v.V) - a₀ σ * ((B y j : ℤ) : v.V))).2 (Eq.trans_lt (congrArg _ (by
        have : (ρ.ω.map Int.cast * B.map Int.cast - ρ.a σ • B.map Int.cast : FlipCondition D.n ℂ) =
            (p : ℂ) • (d : ℂ) • ((ρ.ω.map Int.cast - ρ.a σ • 1) * idealEqFinrank β : FlipCondition D.n ℂ) := by
          rw [← mul_smul_comm, ← mul_smul_comm, ← eCImpl, sub_mul, smul_mul_assoc, one_mul]
        simpa [mul_apply, a₀] using congrFun₂ this y j)) (smImpl (e.smul (natCast_mem _ d) y j) l))
      simpa [mul_apply, mulVec, dotProduct, x, sub_eq_zero] using this)
    obtain ⟨j, x1⟩ : ∃ j, x j ≠ 0 := by_contra fun z => n fun y j => by
      obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun (not_not.1 (not_exists.1 z j)) y)
      have := mul_mem (valuationNatCastDvdNatCastMem (v := v) hp co).2 (intCast_mem _ m)
      rwa [mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (show (p : ℂ) * m = p * (d * idealEqFinrank β y j) by simpa [e] using congrFun₂ eCImpl y j),
        inv_mul_cancel_left₀ (valuationNatCastDvdNatCastMem (v := v) hp co).1] at this
    obtain ⟨s, m, c, e⟩ := s2 _ (cardSubmodule j) (x0 j j) x1
    choose c' e' using fun j' => ln _ (cardSubmodule j) _ (cardSubmodule j') x1 (x0 j j) (x0 j j') (x0 j' j')
    have z : ∀ j' y, x j' y = s y * (c' j' * c) := fun j' y => by rw [e' j', e]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    exact ⟨s, m, d, co, b, B, eB, fun y y' => ⟨d * d * isKillingDistinct D.L ℤ y y', by simp [o, -zsmul_eq_mul]⟩, fun j => c' j * c,
      fun q => x1 (funext fun y => by rw [z, show c' j * c = 0 from congrFun q j, mul_zero]; rfl), Matrix.ext fun y j' => z j' y⟩
  rintro β β' s ⟨d, co, h, B, e, b⟩ ⟨d', optionEquivLeftCoeff, -, B', e', b'⟩
  choose Z z using topEquivFin _ p _ B B' s hp p2 matrixCastEq (by rintro _ (rfl | rfl); exacts [b, b'])
  have o : isAlgebraicIff (of Z) = ((d * d' : ℕ) : ℚ) • (βᵀ * isKillingDistinct D.L ℚ * β') := Matrix.ext fun x y => mul_left_cancel₀ (pow_ne_zero 2 p0) (by
    simpa using (congrArg (Int.cast : ℤ → ℚ) ((z x y).symm.trans (sub_zero _))).trans (congrFun₂ (matrixInProof_58 e e') x y))
  refine toSubringInProof k ?_
  obtain ⟨d0, d1⟩ := valuationNatCastDvdNatCastMem (v := v) hp (co.mul_left optionEquivLeftCoeff)
  have := (castInProof_12 (S := v.V.toSubring) (of Z)).smul d1
  rwa [o, matrixCastMulEq_6, Rat.cast_natCast, inv_smul_smul₀ d0, castEqMatrix, castEqMatrix, show idealEqFinrank (isKillingDistinct D.L ℚ) = isKillingDistinct D.L ℂ from Matrix.ext fun _ _ => Rat.cast_intCast _,
    show idealEqFinrank βᵀ = (idealEqFinrank β)ᵀ from rfl, ← mulIdentity_83 h, mul_assoc, ← castEqMatrix] at this

end PureShimura.NumberFieldValuationCondition_2.X
