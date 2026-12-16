module
public import P.ThetaNullHeights.SiegelMatrices.DerivationCharZeroCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight.ModelConditionCondition
open MvPolynomial Arithmetic.V.EffectiveForm Matrix TrivSqZeroExt

section Laws
variable {𝒞 : Cone} {g : ℕ} (𝓗 : ConeFintypeDecEqLabelData 𝒞 g) {S S' : Type} [CommRing S] [CommRing S']

theorem aevalIdentity_27 {σ : Type} (h : S →+* S') (x : σ → S) (P : MvPolynomial σ ℤ) :
    aeval (h ∘ x) P = h (aeval x P) := by
  simp only [aeval_def]
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem conjIdentityIdentity_13 (h : S →+* S') (x v : 𝒞.θ ⊕ 𝒞.η → S) (a e e') :
    𝓗.conjIdentity (h ∘ x) a (h ∘ v) e e' = h (𝓗.conjIdentity x a v e e') := by
  simp [ConeFintypeDecEqLabelData.conjIdentity, aevalIdentity_27, map_sum]

theorem aevalIdentityEq_2 (h : S →+* S') (x : 𝒞.θ ⊕ 𝒞.η → S) (E₀ e j) :
    𝓗.isOfFinOrderEqValuationIdentity (h ∘ x) E₀ e j = h (𝓗.isOfFinOrderEqValuationIdentity x E₀ e j) := aevalIdentity_27 h x _

theorem conjIdentityIdentity_4 {ι : Type} (s : Finset ι) (x : 𝒞.θ ⊕ 𝒞.η → S) (c : ι → S) (w : ι → 𝒞.θ ⊕ 𝒞.η → S)
    (a e e') : 𝓗.conjIdentity x a (fun l => ∑ i ∈ s, c i * w i l) e e' = ∑ i ∈ s, c i * 𝓗.conjIdentity x a (w i) e e' := by
  simp only [ConeFintypeDecEqLabelData.conjIdentity, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem conjIdentityIdentity_11 (x v : 𝒞.θ ⊕ 𝒞.η → S) (r : S) (a e e') :
    𝓗.conjIdentity x a (fun l => r * v l) e e' = r * 𝓗.conjIdentity x a v e e' := by
  simp only [ConeFintypeDecEqLabelData.conjIdentity, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem compApplyMapMul (h : S →+* S') {x v : 𝒞.θ ⊕ 𝒞.η → S} (H : 𝓗.ConjIdentityInlCondition x v) :
    𝓗.ConjIdentityInlCondition (h ∘ x) (h ∘ v) := by
  intro a e e'
  obtain ⟨h₁, h₂, h₃⟩ := H a e e'
  refine ⟨by rw [conjIdentityIdentity_13, conjIdentityIdentity_13, h₁], fun b => ?_, fun E₀ => ?_⟩
  · simp only [conjIdentityIdentity_13, Function.comp_apply]
    simpa only [map_mul, map_pow] using congrArg h (h₂ b)
  · simp only [conjIdentityIdentity_13, aevalIdentityEq_2, aevalIdentity_27]
    simpa only [map_mul, map_sum] using congrArg h (h₃ E₀)

theorem mapMulMapPow_2 (h : S →+* S') (hh : Function.Injective h) {x v : 𝒞.θ ⊕ 𝒞.η → S}
    (H : 𝓗.ConjIdentityInlCondition (h ∘ x) (h ∘ v)) : 𝓗.ConjIdentityInlCondition x v := by
  intro a e e'
  obtain ⟨h₁, h₂, h₃⟩ := H a e e'
  refine ⟨hh (by rwa [conjIdentityIdentity_13, conjIdentityIdentity_13] at h₁), fun b => hh ?_, fun E₀ => hh ?_⟩
  · rw [map_mul, map_mul, map_pow, map_pow]
    simpa only [conjIdentityIdentity_13, Function.comp_apply] using h₂ b
  · rw [map_mul, map_sum]
    simp only [map_mul]
    simpa only [conjIdentityIdentity_13, aevalIdentityEq_2, aevalIdentity_27] using h₃ E₀

theorem sumGt_49 {ι : Type} (s : Finset ι) {x : 𝒞.θ ⊕ 𝒞.η → S} (c : ι → S) (w : ι → 𝒞.θ ⊕ 𝒞.η → S)
    (H : ∀ i ∈ s, 𝓗.ConjIdentityInlCondition x (w i)) : 𝓗.ConjIdentityInlCondition x fun l => ∑ i ∈ s, c i * w i l := by
  intro a e e'
  simp only [conjIdentityIdentity_4]
  refine ⟨Finset.sum_congr rfl fun i hi => by rw [(H i hi a e e').1], fun b => ?_, fun E₀ => ?_⟩
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by linear_combination c i * (H i hi a e e').2.1 b
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := (H i hi a e e').2.2 E₀
    calc aeval x (𝓗.D E₀) * (c i * 𝓗.conjIdentity x a (w i) e e')
        = c i * (aeval x (𝓗.D E₀) * 𝓗.conjIdentity x a (w i) e e') := by ring
      _ = ∑ j, c i * (𝓗.isOfFinOrderEqValuationIdentity x E₀ e j * 𝓗.conjIdentity x a (w i) (E₀ j) e') := by rw [h, Finset.mul_sum]
      _ = _ := Finset.sum_congr rfl fun j _ => by ring

theorem mulLeftCancelLinearCombination {F : Type} [Field F] {x v : 𝒞.θ ⊕ 𝒞.η → F} {r : F} (hr : r ≠ 0)
    (H : 𝓗.ConjIdentityInlCondition x fun l => r * v l) : 𝓗.ConjIdentityInlCondition x v := by
  intro a e e'
  obtain ⟨h₁, h₂, h₃⟩ := H a e e'
  simp only [conjIdentityIdentity_11] at h₁ h₂ h₃
  refine ⟨mul_left_cancel₀ hr h₁, fun b => mul_left_cancel₀ hr ?_, fun E₀ => mul_left_cancel₀ hr ?_⟩
  · linear_combination h₂ b
  · rw [Finset.mul_sum]
    have hs : ∑ j, r * (𝓗.isOfFinOrderEqValuationIdentity x E₀ e j * 𝓗.conjIdentity x a v (E₀ j) e') =
        ∑ j, 𝓗.isOfFinOrderEqValuationIdentity x E₀ e j * (r * 𝓗.conjIdentity x a v (E₀ j) e') :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hs]
    linear_combination h₃ E₀

end Laws

section Dual
variable {σ S B L : Type} [CommRing S] [CommRing B] [CommRing L]

def mvPolynomialTrivSqZeroExt_2 (x v : σ → S) : MvPolynomial σ ℤ →+* TrivSqZeroExt S S :=
  (aeval fun l => inl (x l) + inr (v l) : MvPolynomial σ ℤ →ₐ[ℤ] TrivSqZeroExt S S).toRingHom

theorem aevalIdentity_599 (x v : σ → S) (P : MvPolynomial σ ℤ) : (mvPolynomialTrivSqZeroExt_2 x v P).fst = aeval x P := by
  have h : (fstHom ℤ S S).comp (aeval fun l => inl (x l) + inr (v l)) = aeval x :=
    MvPolynomial.algHom_ext fun l => by simp
  exact DFunLike.congr_fun h P

theorem aevalIdentity_742 [Fintype σ] [DecidableEq σ] (x v : σ → S) (P : MvPolynomial σ ℤ) :
    (mvPolynomialTrivSqZeroExt_2 x v P).snd = ∑ l, v l * aeval x (pderiv l P) := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [mvPolynomialTrivSqZeroExt_2]
  | add p q hp hq => simp only [map_add, snd_add, hp, hq, Finset.sum_add_distrib, mul_add]
  | mul_X p l hp =>
    have h₁ : (mvPolynomialTrivSqZeroExt_2 x v (X l)).fst = x l := by simp [mvPolynomialTrivSqZeroExt_2]
    have h₂ : (mvPolynomialTrivSqZeroExt_2 x v (X l)).snd = v l := by simp [mvPolynomialTrivSqZeroExt_2]
    rw [map_mul, snd_mul, hp, h₁, h₂, aevalIdentity_599]
    have hs : ∀ m, v m * aeval x (pderiv m (p * X l)) =
        v m * aeval x (pderiv m p) * x l + if m = l then v l * aeval x p else 0 := by
      intro m
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : m = l
      · subst h
        simp
        ring
      · simp [Pi.single_apply, Ne.symm h, h]
        ring
    simp only [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul,
      smul_eq_mul, op_smul_eq_mul]
    ring

def basisFinrank {R : Type} [CommRing R] [Algebra R L] (h : B →+* L) (d : Derivation R L L) :
    B →+* TrivSqZeroExt L L where
  toFun b := inl (h b) + inr (d (h b))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [Derivation.leibniz, smul_eq_mul, op_smul_eq_mul]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext
    · simp
    · simp

theorem mulEqFrame {ι : Type} [Fintype ι] [DecidableEq ι] [inst : Algebra ℤ B] {f : ι → B} {W : B}
    (frameInProof : PDerivationLifts.PartDerivationExpandOnFunData ℤ f W) (ψ : B →+* TrivSqZeroExt L L) (b : B) :
    (ψ W).fst * (ψ b).snd = ∑ i, (ψ (frameInProof.part i b)).fst * (ψ (f i)).snd := by
  obtain rfl : inst = Ring.toIntAlgebra B := Subsingleton.elim _ _
  letI : Algebra B L := ((fstHom ℤ L L).toRingHom.comp ψ).toAlgebra
  let δ : B →+ L := { toFun := fun b => (ψ b).snd, map_zero' := by simp, map_add' := fun a b => by simp }
  let D : Derivation ℤ B L := Derivation.mk' δ.toIntLinearMap fun a b => by
    simp [δ, snd_mul, Algebra.smul_def, RingHom.algebraMap_toAlgebra, op_smul_eq_mul]
    ring
  have key := congrArg D.liftKaehlerDifferential (frameInProof.expand b)
  simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, Algebra.smul_def,
    RingHom.algebraMap_toAlgebra] at key
  simpa [D, δ] using key

end Dual

theorem aevalCone : DerivationCharZeroCondition := by
  intro g M s T R U _ _ _ hU hgen F _ _ x hx v hvImpl
  obtain ⟨α, hα⟩ := hx.2
  obtain ⟨n, b, hn, hΔ⟩ := (hU α).2
  have hMvPolynomialEqBy_7 : aeval x (T.cone.Δ α) ≠ 0 := by
    rw [hΔ, map_nsmul, nsmul_eq_mul]
    refine mul_ne_zero ?_ hα.ne_zero
    exact_mod_cast (Nat.pos_of_dvd_of_pos hn (pow_pos (Nat.factorial_pos s) b)).ne'
  obtain ⟨k, f, E, hWfImpl, -, q, hq⟩ := T.hConeNotMem_2 α
  have hAevalDistinct_16 : aeval x (T.ch k) ≠ 0 := fun h => hMvPolynomialEqBy_7 (by rw [hq]; simp [h])
  have hWx : aeval x (T.cone.W f) ≠ 0 := fun h => hMvPolynomialEqBy_7 (by rw [hq]; simp [h])
  set u : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ := C (T.N₀ : ℤ) * T.ch k with hu
  have tendstoAtTop_26 : aeval x u ≠ 0 := by
    have hC : aeval x (C (T.N₀ : ℤ) : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) = (T.N₀ : F) := by simp
    rw [hu, map_mul, hC]
    exact mul_ne_zero (by exact_mod_cast T.hValuePos_11.ne') hAevalDistinct_16
  let ι := algebraMap T.cone.subalgebraInProof_17 (T.cone.LocalizationAwayCarrier u)
  let frameInProof : PDerivationLifts.PartDerivationExpandOnFunData ℤ (fun s => ι (T.cone.zMod_22 (X (.inl (T.hConeEquiv.symm (T.hConeEquivFrame f s))))))
      (ι (T.cone.zMod_22 (T.cone.W f))) := T.partDerivative T.N₀ dvd_rfl k f hWfImpl
  have hI : ∀ G ∈ T.cone.I, mvPolynomialTrivSqZeroExt_2 x v G = 0 := fun G hG => by
    ext
    · rw [aevalIdentity_599, hx.1 G hG]
      rfl
    · rw [aevalIdentity_742]
      exact hvImpl G hG
  let matrixInProof_953 : T.cone.subalgebraInProof_17 →+* TrivSqZeroExt F F := Ideal.Quotient.lift T.cone.I (mvPolynomialTrivSqZeroExt_2 x v) hI
  have hIsUnitEqMatrix : IsUnit (matrixInProof_953 (T.cone.zMod_22 u)) := by
    rw [isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
    simpa [matrixInProof_953, aevalIdentity_599] using tendstoAtTop_26
  let ψ : T.cone.LocalizationAwayCarrier u →+* TrivSqZeroExt F F := IsLocalization.Away.lift (T.cone.zMod_22 u) hIsUnitEqMatrix
  have hψ : ∀ P, ψ (ι (T.cone.zMod_22 P)) = mvPolynomialTrivSqZeroExt_2 x v P := fun P => by
    simp [ψ, matrixInProof_953, ι, IsLocalization.Away.lift_eq]
  let φ : T.cone.LocalizationAwayCarrier u →+* F := (fstHom ℤ F F).toRingHom.comp ψ
  have hφ : ∀ P, φ (ι (T.cone.zMod_22 P)) = aeval x P := fun P => by
    simp [φ, hψ, aevalIdentity_599]
  have hMulEqMulMem : ∀ G ∈ T.cone.I, T.ρ G = 0 := fun G hG => by
    rw [← RingHom.mem_ker, T.hRingHomEqCone]
    exact hG
  let ρ₀ : T.cone.subalgebraInProof_17 →+* FractionRingSubalgebraOpensCarrier g := Ideal.Quotient.lift T.cone.I T.ρ hMulEqMulMem
  have hOneBound_25 : Function.Injective ρ₀ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, ← T.hRingHomEqCone]
    exact ha
  have hIsUnitEqBy_3 : IsUnit (ρ₀ (T.cone.zMod_22 u)) := by
    rw [isUnit_iff_ne_zero]
    intro h
    have hmem : u ∈ T.cone.I := (Ideal.Quotient.eq_zero_iff_mem).mp (hOneBound_25 (h.trans (map_zero ρ₀).symm))
    have hch : T.ρ (T.ch k) ≠ 0 := fun h' => T.hConeNotMem k (by rw [← T.hRingHomEqCone]; exact h')
    have hN : (T.N₀ : FractionRingSubalgebraOpensCarrier g) ≠ 0 := by
      rw [← map_natCast (algebraMap ℚ (FractionRingSubalgebraOpensCarrier g))]
      exact (map_ne_zero _).mpr (by exact_mod_cast T.hValuePos_11.ne')
    have hCone_6 := hMulEqMulMem u hmem
    rw [hu, map_mul, show T.ρ (C (T.N₀ : ℤ)) = (T.N₀ : FractionRingSubalgebraOpensCarrier g) by simp] at hCone_6
    exact mul_ne_zero hN hch hCone_6
  let ρ₁ : T.cone.LocalizationAwayCarrier u →+* FractionRingSubalgebraOpensCarrier g := IsLocalization.Away.lift (T.cone.zMod_22 u) hIsUnitEqBy_3
  have hSizeLePow : ∀ P, ρ₁ (ι (T.cone.zMod_22 P)) = T.ρ P := fun P => by
    simp [ρ₁, ρ₀, ι, IsLocalization.Away.lift_eq]
  have hIsLocalizationIdentity_6 : ∀ a, ρ₁ (ι a) = ρ₀ a := fun a => IsLocalization.Away.lift_eq _ _ a
  have hinj : Function.Injective ρ₁ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S := T.cone.LocalizationAwayCarrier u) (Submonoid.powers (T.cone.zMod_22 u)) y
    dsimp only at hy ⊢
    have h := congrArg ρ₁ (IsLocalization.mk'_spec (T.cone.LocalizationAwayCarrier u) a s)
    rw [map_mul, hy, zero_mul, hIsLocalizationIdentity_6, eq_comm, ← map_zero ρ₀] at h
    rw [hOneBound_25 h, IsLocalization.mk'_zero]
  let coneInl : arithmeticAbelianHeights_4 g → T.cone.θ ⊕ T.cone.η := fun i => .inl (T.hConeEquiv.symm (T.hConeEquivFrame f i))
  let wt : arithmeticAbelianHeights_4 g → T.cone.θ ⊕ T.cone.η → FractionRingSubalgebraOpensCarrier g := fun i l => ρ₁ (frameInProof.part i (ι (T.cone.zMod_22 (X l))))
  let unitsEqMul : arithmeticAbelianHeights_4 g → T.cone.θ ⊕ T.cone.η → FractionRingSubalgebraOpensCarrier g := fun t l => derivationInProof_42 g t (T.ρ (X l))
  let Jm : Matrix (arithmeticAbelianHeights_4 g) (arithmeticAbelianHeights_4 g) (FractionRingSubalgebraOpensCarrier g) := Matrix.of fun i t => unitsEqMul t (coneInl i)
  have hgexp : ∀ t l, T.ρ (T.cone.W f) * unitsEqMul t l = ∑ i, wt i l * Jm i t := by
    intro t l
    have h := mulEqFrame frameInProof (basisFinrank ρ₁ (derivationInProof_42 g t)) (ι (T.cone.zMod_22 (X l)))
    simp only [basisFinrank, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, fst_add, snd_add, fst_inl, fst_inr,
      snd_inl, snd_inr, add_zero, zero_add, hSizeLePow] at h
    exact h
  have hJImpl : Jm.det ≠ 0 := by
    intro h0
    have hjacImpl : Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.matrixDependent (fun s => expInProof_5 M (T.hConeEquivFrame f s)) = 0 := by
      apply IsFractionRing.injective (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)
      rw [map_zero, ← h0, Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.matrixDependent, RingHom.map_det]
      congr 1
      ext i t
      simp [Jm, unitsEqMul, coneInl, derivationInProof_42, T.hInlEqAlgebraMap, Arithmetic.MatrixConditionSubmonoidSingleData.Derivation.derivationDerivation]
    apply hWfImpl
    rw [← T.hRingHomEqCone, RingHom.mem_ker, T.hConeEqAlgebraMap, subalgebraOpens_3, subalgebraOpens_5, hjacImpl]
    simp
  have hwt : ∀ i, wt i = fun l => ∑ t, (T.ρ (T.cone.W f) * Jm⁻¹ t i) * unitsEqMul t l := by
    intro i
    funext l
    have hinv : Jm * Jm⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hJImpl)
    calc wt i l = ∑ j, wt j l * (Jm * Jm⁻¹) j i := by simp [hinv, Matrix.one_apply]
      _ = ∑ t, (∑ j, wt j l * Jm j t) * Jm⁻¹ t i := by
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := Finset.sum_congr rfl fun t _ => by rw [← hgexp t l]; ring
  have hB : ∀ i, (coneInProof_16 T R U).ConjIdentityInlCondition (fun l => ι (T.cone.zMod_22 (X l)))
      fun l => frameInProof.part i (ι (T.cone.zMod_22 (X l))) := by
    intro i
    refine mapMulMapPow_2 _ ρ₁ hinj ?_
    have e₁ : (ρ₁ ∘ fun l => ι (T.cone.zMod_22 (X l))) = fun l => T.ρ (X l) := funext fun l => hSizeLePow _
    have e₂ : (ρ₁ ∘ fun l => frameInProof.part i (ι (T.cone.zMod_22 (X l)))) = wt i := rfl
    rw [e₁, e₂, hwt i]
    exact sumGt_49 _ _ _ _ fun t _ => hgen t
  have hx' : (φ ∘ fun l => ι (T.cone.zMod_22 (X l))) = x := funext fun l => by simp [hφ]
  have hexpImpl : (fun l => aeval x (T.cone.W f) * v l) =
      fun l => ∑ i, v (coneInl i) * φ (frameInProof.part i (ι (T.cone.zMod_22 (X l)))) := by
    funext l
    have h := mulEqFrame frameInProof ψ (ι (T.cone.zMod_22 (X l)))
    have h₂ : ∀ l, (mvPolynomialTrivSqZeroExt_2 x v (X l)).snd = v l := fun l => by simp [mvPolynomialTrivSqZeroExt_2]
    simp only [hψ, aevalIdentity_599, h₂] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine mulLeftCancelLinearCombination _ hWx ?_
  rw [hexpImpl]
  refine sumGt_49 _ _ _ _ fun i _ => ?_
  have := compApplyMapMul _ φ (hB i)
  rwa [hx'] at this

end Arithmetic.AbelianHeights.ThetaNullHeight.ModelConditionCondition
