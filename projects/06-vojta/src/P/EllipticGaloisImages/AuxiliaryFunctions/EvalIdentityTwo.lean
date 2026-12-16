module

public import P.EllipticGaloisImages.AuxiliaryFunctions.FinsuppMemSupport2
public import P.EllipticGaloisImages.AuxiliaryFunctions.ExistsZMod2
public import P.EllipticGaloisImages.AuxiliaryFunctions.MvPowerSeriesIdentity3
public import P.EllipticGaloisImages.AuxiliaryFunctions.Isomorphic2
public import P.EllipticGaloisImages.AuxiliaryFunctions.IccIdentity

@[expose] public section

namespace LargeGaloisImage.E
open Corollaries hiding matrixZMod_3 DetModularGroupCondition finsuppSingle iccZMod_3 zModFinsuppSingle zModMatrixZMod iccZMod qParamIccZMod qParamIccZMod_2
  icc modularFormDiscriminant_3 iccZMod_2 iccZModIcc mvPowerSeriesSubring zModStdAddChar_2 mvPolynomialInProof_27 univFilter CoreMatrixZModSubringQParamData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : matrixZMod_3 p}
  {F : CardZModCondition p → matrixZMod_2 p → ℍ → ℂ} {ψ : CardZModCondition p}

private theorem zModEqOne_4 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  change ((Int.castRingHom (ZMod p)).mapMatrix g.1).det = 1
  rw [← RingHom.map_det, g.2, map_one]

private theorem zModEqDet (g : SL(2, ℤ)) (hψ : ψ.subalgebraInProof t) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).subalgebraInProof t := by
  exact hψ.idealInProof g

private theorem zModEqT (g : SL(2, ℤ)) (hψ : ψ.subalgebraInProof t) :
    (ψ * g.1.map ((↑) : ℤ → ZMod p)).subalgebraInProof t := by
  exact hψ.right (by simp [zModEqOne_4])

private theorem zModEqOne_3 (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
  change (Int.castRingHom (ZMod p)).mapMatrix g.1 * (Int.castRingHom (ZMod p)).mapMatrix (g⁻¹).1 = 1
  rw [← map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, map_one]

private theorem zModAdjugate (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).adjugate = (g⁻¹).1.map ((↑) : ℤ → ZMod p) := by
  change ((Int.castRingHom (ZMod p)).mapMatrix g.1).adjugate =
    (Int.castRingHom (ZMod p)).mapMatrix (g⁻¹).1
  rw [← RingHom.map_adjugate, Matrix.SpecialLinearGroup.coe_inv]

private theorem adjugateEqT (hψ : ψ.subalgebraInProof t) : ψ.adjugateFactorial.subalgebraInProof t := by
  exact hψ.countableLeIntermediateField

omit [Fact p.Prime] in
private theorem hasSumGtQParam_2 {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, SummableExpCondition p A (b i) (β i)) (M : Fin r → Fin r → ℂ) (w : Fin r → ℂ) (τ : ℍ) :
    HasSum (fun l => (∑ i, ∑ i', M i i' * w i * β i' l) * qParam p τ ^ l)
      (qParam p τ ^ A * ∑ i, ∑ i', M i i' * w i * b i' τ) := by
  have h := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun i' (_ : i' ∈ Finset.univ) =>
    ((hb i').2 τ).mul_left (M i i' * w i)
  convert h using 1
  · funext l
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

omit [Fact p.Prime] in
private theorem hasSumGtQParam {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, SummableExpCondition p A (b i) (β i)) (M : Fin r → Fin r → ℂ) (v : Fin r → ℂ) (τ : ℍ) :
    HasSum (fun k => (∑ i, ∑ i', M i i' * β i k * v i') * qParam p τ ^ k)
      (qParam p τ ^ A * ∑ i, ∑ i', M i i' * b i τ * v i') := by
  have h := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun i' (_ : i' ∈ Finset.univ) =>
    ((hb i).2 τ).mul_left (M i i' * v i')
  convert h using 1
  · funext k
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

omit [Fact p.Prime] in
private theorem sumIdentity_111 {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, SummableExpCondition p A (b i) (β i)) {M M' : Fin r → Fin r → ℂ}
    (h : ∀ k l, ∑ i, ∑ i', M i i' * β i k * β i' l = ∑ i, ∑ i', M' i i' * β i k * β i' l)
    (τ₁ τ₂ : ℍ) :
    ∑ i, ∑ i', M i i' * b i τ₁ * b i' τ₂ = ∑ i, ∑ i', M' i i' * b i τ₁ * b i' τ₂ := by
  have mulLeAdd : ∀ k, ∑ i, ∑ i', M i i' * β i k * b i' τ₂ = ∑ i, ∑ i', M' i i' * β i k * b i' τ₂ := by
    intro k
    have h1 := hasSumGtQParam_2 hb M (fun i => β i k) τ₂
    have h2 := hasSumGtQParam_2 hb M' (fun i => β i k) τ₂
    simp only [h k] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)
  have h1 := hasSumGtQParam hb M (fun i' => b i' τ₂) τ₁
  have h2 := hasSumGtQParam hb M' (fun i' => b i' τ₂) τ₁
  simp only [mulLeAdd] at h1
  exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)

private theorem finsuppEqE (e : Fin 2 →₀ ℕ) :
    Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) = e := by
  ext i
  fin_cases i <;> simp

private theorem sNeSubring (σ : subringInProof_6 p ≃+* subringInProof_6 p) :
    ∃ s : ZMod p, s ≠ 0 ∧ σ (subringInProof_48 p) = subringInProof_48 p ^ s.val := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hζ : ((subringInProof_48 p : subringInProof_6 p) : ℂ) = ZMod.stdAddChar (1 : ZMod p) := rfl
  have hpowImpl : ∀ l : ℕ, ((subringInProof_48 p : subringInProof_6 p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [hζ, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  have hprim : IsPrimitiveRoot ((subringInProof_48 p : subringInProof_6 p) : ℂ) p := by
    refine ⟨by rw [hpowImpl, ZMod.natCast_self, AddChar.map_zero_eq_one], fun l hl => ?_⟩
    rw [hpowImpl, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).mp (ZMod.injective_stdAddChar hl)
  have oneLeExpExp : subringInProof_48 p ^ p = 1 := Subtype.ext (by push_cast; exact hprim.pow_eq_one)
  have hCardEqLeAddRight : ((σ (subringInProof_48 p) : subringInProof_6 p) : ℂ) ^ p = 1 := by
    have h1 : σ (subringInProof_48 p) ^ p = 1 := by rw [← map_pow, oneLeExpExp, map_one]
    exact_mod_cast congrArg (fun x : subringInProof_6 p => (x : ℂ)) h1
  obtain ⟨i, hi, hi'⟩ := hprim.eq_pow_of_pow_eq_one hCardEqLeAddRight
  have hvalImpl : ((i : ZMod p)).val = i := ZMod.val_natCast_of_lt hi
  refine ⟨(i : ZMod p), fun h0 => ?_, ?_⟩
  · have hi0Impl : i = 0 := by rw [← hvalImpl, h0, ZMod.val_zero]
    subst hi0Impl
    have h1 : σ (subringInProof_48 p)     = σ 1 := by
      refine Subtype.ext ?_
      rw [map_one, ← hi', pow_zero]
      rfl
    have h2 := σ.injective h1
    have h3 : ZMod.stdAddChar   (1 : ZMod p) = ZMod.stdAddChar (0 : ZMod p) := by
      rw [AddChar.map_zero_eq_one, ← hζ, h2]
      rfl
    exact one_ne_zero (ZMod.injective_stdAddChar h3)
  · refine Subtype.ext ?_
    rw [hvalImpl]
    push_cast
    exact hi'.symm

theorem evalIdentityTwo : PositivityCountCondition := fun p _ t N₀ m₀ c F A hp ht H hA valuationWithZero_4 => by
  classical
  have hF := corollariesInProof_39
  obtain ⟨ratFuncEqTop, S, K, r, e, n, m, R, hn, hT⟩ := H.zModIdentity_32 hF hp ht hA
  obtain ⟨G, hG, -⟩ := H.detEqMvPowerSeries ht hA
  have hPowEqMatrix : ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∀ (g : SL(2, ℤ)) (k : ℕ) τ,
      ratFuncEqTop (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) = ratFuncEqTop ψ k τ := by
    intro ψ hψ g k τ
    have h := (hT ψ hψ).2.2.1 g k τ
    rw [H.zModEqIccZMod hF hp ht hψ g, sub_self] at h
    rw [h]
    split_ifs with hk
    · exact absurd hk (not_lt.mpr (Int.natCast_nonneg k))
    · simp
  have hsmulImpl : ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∀ (g : SL(2, ℤ)) k τ,
      ratFuncEqTop ψ k (g • τ) = ratFuncEqTop ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) k τ := by
    intro ψ hψ g k τ
    have h := hPowEqMatrix _ (zModEqDet g⁻¹ hψ) g k τ
    rwa [CardZModCondition.mulIdentity_256, zModEqOne_3, CardZModCondition.matrixZModIdentity_9] at h
  let b : Fin r → ℍ → ℂ := fun i => ratFuncEqTop (e i).1.1 (e i).2
  let β : Fin r → ℕ → subringInProof_6 p := fun i j =>
    MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 j) (S (e i).1.1)
  have hb : ∀ i, SummableExpCondition p A (b i) fun j => (β i j : ℂ) := fun i => (hT _ (e i).1.2).2.1 _
  have hm : ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∀ k l, ∑ i, ∑ i', m ψ i i' * β i k * β i' l =
      n * MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ) :=
    fun ψ hψ => (hT ψ hψ).2.2.2.2.1
  refine ⟨r, b, β, n, m, R,
    { pos := ⟨H.1, hn⟩
      pole := valuationWithZero_4
      expansion := hb
      integerInProof := ?_
      level := ?_
      tensor := fun ψ τ₁ τ₂ hψ => (hT ψ hψ).2.2.2.2.2.1 τ₁ τ₂
      twist := ?_
      continuousPlaceEq := ?_
      integral := fun ψ hψ k l => ⟨_, hm ψ hψ k l⟩
      agree := fun ψ hψ => (hT ψ hψ).2.2.2.2.2.2.2.2
      natAbsBound_2 := hA
      shape := fun ψ hψ => ⟨G ψ, fun x => by
        rw [hm ψ hψ, finsuppEqE, HasSumMvPowerSeriesCondition.isomorphicImpl (hT ψ hψ).1 (hG ψ hψ),
          mul_comm (G ψ)]⟩ }⟩
  ·
    intro g i
    refine ⟨e.symm (⟨(g⁻¹).1.map ((↑) : ℤ → ZMod p) * (e i).1.1, zModEqDet g⁻¹ (e i).1.2⟩,
      (e i).2), fun τ => ?_⟩
    simp only [b, Equiv.apply_symm_apply]
    exact hsmulImpl _ (e i).1.2 g _ τ
  ·
    intro g i hg τ
    have h := hPowEqMatrix _ (e i).1.2 g (e i).2 τ
    rwa [show g.1.map ((↑) : ℤ → ZMod p) = 1 from hg, CardZModCondition.matrixZModIdentity_9] at h
  ·
    intro σ
    obtain ⟨s, hs, hσ⟩ := sNeSubring σ
    let D : CardZModCondition p → CardZModCondition p := fun ψ => !![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]
    let D' : CardZModCondition p → CardZModCondition p := fun ψ => !![1, 0; 0, s] * ψ * !![1, 0; 0, s⁻¹]
    have hd₁ : (!![1, 0; 0, s⁻¹] : matrixZMod_2 p) * !![1, 0; 0, s] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hs]
    have hd₂ : (!![1, 0; 0, s] : matrixZMod_2 p) * !![1, 0; 0, s⁻¹] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hs]
    have hDetIdentity_14 : ∀ {ψ : CardZModCondition p}, ψ.subalgebraInProof t → (D ψ).subalgebraInProof t := fun h => h.conj hs
    have hDetIdentity_13 : ∀ {ψ : CardZModCondition p}, ψ.subalgebraInProof t → (D' ψ).subalgebraInProof t := fun h => (h.left (by simpa using hs)).right (by simpa using hs)
    have hDD' : ∀ ψ, D (D' ψ) = ψ := fun ψ => by
      simp only [D, D', CardZModCondition.mulIdentity_395, CardZModCondition.mulIdentity_256, CardZModCondition.mulIdentity_425, hd₁, CardZModCondition.matrixZModIdentity_9, CardZModCondition.matrixZModIdentity_11]
    have hQParamNeZero : ∀ ψ, D' (D ψ) = ψ := fun ψ => by
      simp only [D, D', CardZModCondition.mulIdentity_395, CardZModCondition.mulIdentity_256, CardZModCondition.mulIdentity_425, hd₂, CardZModCondition.matrixZModIdentity_9, CardZModCondition.matrixZModIdentity_11]
    let mapDomainEqDegree : {ψ : CardZModCondition p // ψ.subalgebraInProof t} × Fin (K + 1) ≃
        {ψ : CardZModCondition p // ψ.subalgebraInProof t} × Fin (K + 1) :=
      { toFun := fun x => (⟨D x.1.1, hDetIdentity_14 x.1.2⟩, x.2)
        invFun := fun x => (⟨D' x.1.1, hDetIdentity_13 x.1.2⟩, x.2)
        left_inv := fun x => Prod.ext (Subtype.ext (hQParamNeZero _)) rfl
        right_inv := fun x => Prod.ext (Subtype.ext (hDD' _)) rfl }
    let u : Equiv.Perm (Fin r) := (e.trans mapDomainEqDegree).trans e.symm
    have hu : ∀ i, e (u i) = mapDomainEqDegree (e i) := fun i => by simp [u]
    have hMulEqMulLeMulOfNonnegLeft_3 : ∀ i k, σ (β i k) = β (u i) k := by
      intro i k
      have hmapImpl := H.mvPowerSeriesIdentity_4 ht (e i).1.2 σ hs hσ (hT _ (e i).1.2).1
        (hT _ (hDetIdentity_14 (e i).1.2)).1
      simp only [β, hu]
      have h :=
        congrArg (MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 k)) hmapImpl
      rw [MvPowerSeries.coeff_map] at h
      exact h
    refine ⟨u, hMulEqMulLeMulOfNonnegLeft_3, fun ψ hψ => ⟨D ψ, hDetIdentity_14 hψ, fun τ₁ τ₂ => ?_⟩⟩
    have hDetIdentity_9 : (D ψ).subalgebraInProof t := hDetIdentity_14 hψ
    have hmapImpl := H.mvPowerSeriesIdentity_4 ht hψ σ hs hσ (hT ψ hψ).1 (hT _ hDetIdentity_9).1
    rw [(hT _ hDetIdentity_9).2.2.2.2.2.1 τ₁ τ₂]
    have hreImpl : ∑ i, ∑ i', (σ (m ψ i i') : ℂ) * b (u i) τ₁ * b (u i') τ₂ =
        ∑ j, ∑ j', (σ (m ψ (u.symm j) (u.symm j')) : ℂ) * b j τ₁ * b j' τ₂ :=
      Fintype.sum_equiv u _ _ fun i => Fintype.sum_equiv u _ _ fun i' => by simp
    rw [hreImpl]
    refine sumIdentity_111 hb (fun k l => ?_) τ₁ τ₂
    have key : ∑ j, ∑ j', σ (m ψ (u.symm j) (u.symm j')) * β j k * β j' l =
        n * MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S (D ψ)) := by
      have h1 : ∑ j, ∑ j', σ (m ψ (u.symm j) (u.symm j')) * β j k * β j' l =
          σ (∑ i, ∑ i', m ψ i i' * β i k * β i' l) := by
        rw [map_sum]
        symm
        refine Fintype.sum_equiv u _ _ fun i => ?_
        rw [map_sum]
        refine Fintype.sum_equiv u _ _ fun i' => ?_
        simp only [Equiv.symm_apply_apply, map_mul, hMulEqMulLeMulOfNonnegLeft_3]
      rw [h1, hm ψ hψ, map_mul, map_natCast]
      congr 1
      have h := congrArg (MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l)) hmapImpl
      rw [MvPowerSeries.coeff_map] at h
      exact h
    have h2 := congrArg (fun x : subringInProof_6 p => (x : ℂ)) key
    have h3 := congrArg (fun x : subringInProof_6 p => (x : ℂ)) (hm _ hDetIdentity_9 k l)
    push_cast at h2 h3
    rw [h3, ← h2]
  ·
    suffices k : ∀ (ψ : CardZModCondition p) (g₁ g₂ : SL(2, ℤ)) τ₁ τ₂, ψ.subalgebraInProof t →
        R (g₂.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g₂ • τ₂) = R ψ τ₁ τ₂ ∧
          R ψ (g₁ • τ₁) τ₂ = R (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) τ₁ τ₂ from fun ψ g h τ₁ τ₂ hψ =>
      (congrArg (R · τ₁ (g • τ₂)) ((CardZModCondition.mulIdentity_395 _ _ ψ).trans (CardZModCondition.sumIdentity_32 _ _ ψ)).symm).trans
        ((k _ h g τ₁ τ₂ (zModEqT h hψ)).1.trans (k ψ h g τ₁ τ₂ hψ).2.symm)
    intro ψ g₁ g₂ τ₁ τ₂ hψ
    have hAnalyticAtEqContDiffAtImplicit : ψ.adjugateFactorial.subalgebraInProof t := adjugateEqT hψ
    constructor
    · have h1 := (hT _ (zModEqDet g₂ hψ)).2.2.2.2.2.2.1 τ₁ (g₂ • τ₂)
      have h2 := (hT ψ hψ).2.2.2.2.2.2.1 τ₁ τ₂
      simp only [hPowEqMatrix ψ hψ g₂] at h1
      exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)
    · have h1 := (hT ψ hψ).2.2.2.2.2.2.2.1 (g₁ • τ₁) τ₂
      have h2 := (hT _ (zModEqT g₁ hψ)).2.2.2.2.2.2.2.1 τ₁ τ₂
      have hadj : (ψ * g₁.1.map ((↑) : ℤ → ZMod p)).adjugateFactorial =
          (g₁⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ.adjugateFactorial := by
        rw [CardZModCondition.adjugateFactorialEqAdjugate, zModAdjugate]
      simp only [hsmulImpl _ hAnalyticAtEqContDiffAtImplicit g₁, ← hadj] at h1
      exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)

end LargeGaloisImage.E
