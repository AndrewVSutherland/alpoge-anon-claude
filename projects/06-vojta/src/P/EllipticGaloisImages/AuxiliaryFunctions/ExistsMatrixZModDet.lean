module
public import P.EllipticGaloisImages.AuxiliaryFunctions.FinsuppMemSupport
public import P.EllipticGaloisImages.AuxiliaryFunctions.ExistsZMod
public import P.EllipticGaloisImages.AuxiliaryFunctions.MvPowerSeriesIdentity2
public import P.EllipticGaloisImages.AuxiliaryFunctions.MvPowerSeriesIdentity
public import P.EllipticGaloisImages.AuxiliaryFunctions.Isomorphic2
public import P.EllipticGaloisImages.AuxiliaryFunctions.MulBound

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : matrixZMod_3 p}
  {F : matrixZMod_2 p → matrixZMod_2 p → ℍ → ℂ} {ψ : matrixZMod_2 p}

private theorem zModEqOne_4 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  change ((Int.castRingHom (ZMod p)).mapMatrix g.1).det = 1
  rw [← RingHom.map_det, g.2, map_one]

private theorem zModEqDet (g : SL(2, ℤ)) (hψ : ψ.det = t) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = t := by
  rw [Matrix.det_mul, zModEqOne_4, one_mul, hψ]

private theorem zModEqT (g : SL(2, ℤ)) (hψ : ψ.det = t) :
    (ψ * g.1.map ((↑) : ℤ → ZMod p)).det = t := by
  rw [Matrix.det_mul, zModEqOne_4, mul_one, hψ]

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

private theorem adjugateEqT (hψ : ψ.det = t) : ψ.adjugate.det = t := by
  rw [Matrix.det_adjugate, Fintype.card_fin, hψ]
  norm_num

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

theorem DetModularGroupCondition.existsMatrixZModDet_2 (hF : PrimeMatrixCondition_3) (H : DetModularGroupCondition t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) :
    ∃ A r b β n m R, CoreMatrixZModSubringQParamData c m₀ N₀ t A r b β n m R := by
  classical
  have hEvalEqZero_2 : (!![1, 0; 0, t] : matrixZMod_2 p).det = t := by simp [Matrix.det_fin_two_of]
  set A : ℕ := (iccZModIcc 0 c !![1, 0; 0, t] m₀ N₀).toNat with hAEqAdd
  have hA : ∀ ψ : matrixZMod_2 p, ψ.det = t → ∀ k, iccZModIcc k c ψ m₀ N₀ ≤ A := fun ψ hψ k =>
    (H.hunitIsUnitEq hF hp ht hψ hEvalEqZero_2 k 0).le.trans (Int.self_le_toNat _)
  have hN : 10 ^ 7 ≤ N₀ := H.1
  have frameInProof_4 : A ≤ 1980 * p * N₀ := by
    have h := H.mulBoundInProof_64 hF hp ht hEvalEqZero_2 0
    exact Int.toNat_le.mpr (by exact_mod_cast h)
  have valuationWithZero_4 : A ≤ 10 ^ 8 * p * (N₀ / 50000) :=
    calc A ≤ p * (1980 * N₀) := frameInProof_4.trans_eq (by ring)
      _ ≤ p * (10 ^ 8 * (N₀ / 50000)) := Nat.mul_le_mul_left p (by omega)
      _ = 10 ^ 8 * p * (N₀ / 50000) := by ring
  obtain ⟨ratFuncEqTop, S, K, r, e, n, m, R, hn, hT⟩ := H.zModIdentity_32 hF hp ht hA
  obtain ⟨G, hG, -⟩ := H.detEqMvPowerSeries ht hA
  have hPowEqMatrix : ∀ ψ : matrixZMod_2 p, ψ.det = t → ∀ (g : SL(2, ℤ)) (k : ℕ) τ,
      ratFuncEqTop (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) = ratFuncEqTop ψ k τ := by
    intro ψ hψ g k τ
    have h := (hT ψ hψ).2.2.1 g k τ
    rw [H.zModEqIccZMod hF hp ht hψ g, sub_self] at h
    rw [h]
    split_ifs with hk
    · exact absurd hk (not_lt.mpr (Int.natCast_nonneg k))
    · simp
  have hsmulImpl : ∀ ψ : matrixZMod_2 p, ψ.det = t → ∀ (g : SL(2, ℤ)) k τ,
      ratFuncEqTop ψ k (g • τ) = ratFuncEqTop ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) k τ := by
    intro ψ hψ g k τ
    have h := hPowEqMatrix _ (zModEqDet g⁻¹ hψ) g k τ
    rwa [← Matrix.mul_assoc, zModEqOne_3, Matrix.one_mul] at h
  let b : Fin r → ℍ → ℂ := fun i => ratFuncEqTop (e i).1.1 (e i).2
  let β : Fin r → ℕ → subringInProof_6 p := fun i j =>
    MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 j) (S (e i).1.1)
  have hb : ∀ i, SummableExpCondition p A (b i) fun j => (β i j : ℂ) := fun i => (hT _ (e i).1.2).2.1 _
  have hm : ∀ ψ : matrixZMod_2 p, ψ.det = t → ∀ k l, ∑ i, ∑ i', m ψ i i' * β i k * β i' l =
      n * MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ) :=
    fun ψ hψ => (hT ψ hψ).2.2.2.2.1
  refine ⟨A, r, b, β, n, m, R,
    { pos := ⟨by omega, hn⟩
      pole := valuationWithZero_4
      expansion := hb
      integerInProof := ?_
      level := ?_
      tensor := fun ψ τ₁ τ₂ hψ => (hT ψ hψ).2.2.2.2.2.1 τ₁ τ₂
      twist := ?_
      continuousPlaceEq := ?_
      differentiableOnIdentity_2 := ?_
      agree := fun ψ hψ => (hT ψ hψ).2.2.2.2.2.2.2.2
      factorialIdentity := fun ψ hψ => by rw [H.hunitIsUnitEq hF hp ht hψ hEvalEqZero_2 0 0]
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
    rwa [hg, Matrix.one_mul] at h
  ·
    intro σ
    obtain ⟨s, hs, hσ⟩ := sNeSubring σ
    let D : matrixZMod_2 p → matrixZMod_2 p := fun ψ => !![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]
    let D' : matrixZMod_2 p → matrixZMod_2 p := fun ψ => !![1, 0; 0, s] * ψ * !![1, 0; 0, s⁻¹]
    have hd₁ : (!![1, 0; 0, s⁻¹] : matrixZMod_2 p) * !![1, 0; 0, s] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hs]
    have hd₂ : (!![1, 0; 0, s] : matrixZMod_2 p) * !![1, 0; 0, s⁻¹] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hs]
    have hDetIdentity_14 : ∀ ψ : matrixZMod_2 p, (D ψ).det = ψ.det := by
      intro ψ
      simp only [D, Matrix.det_mul, Matrix.det_fin_two_of]
      field_simp
      ring
    have hDetIdentity_13 : ∀ ψ : matrixZMod_2 p, (D' ψ).det = ψ.det := by
      intro ψ
      simp only [D', Matrix.det_mul, Matrix.det_fin_two_of]
      field_simp
      ring
    have hDD' : ∀ ψ, D (D' ψ) = ψ := by
      intro ψ
      have h : D (D' ψ) =
          (!![1, 0; 0, s⁻¹] * !![1, 0; 0, s]) * ψ * (!![1, 0; 0, s⁻¹] * !![1, 0; 0, s]) := by
        simp only [D, D', Matrix.mul_assoc]
      rw [h, hd₁, Matrix.one_mul, Matrix.mul_one]
    have hQParamNeZero : ∀ ψ, D' (D ψ) = ψ := by
      intro ψ
      have h : D' (D ψ) =
          (!![1, 0; 0, s] * !![1, 0; 0, s⁻¹]) * ψ * (!![1, 0; 0, s] * !![1, 0; 0, s⁻¹]) := by
        simp only [D, D', Matrix.mul_assoc]
      rw [h, hd₂, Matrix.one_mul, Matrix.mul_one]
    let mapDomainEqDegree : {ψ : matrixZMod_2 p // ψ.det = t} × Fin (K + 1) ≃
        {ψ : matrixZMod_2 p // ψ.det = t} × Fin (K + 1) :=
      { toFun := fun x => (⟨D x.1.1, (hDetIdentity_14 _).trans x.1.2⟩, x.2)
        invFun := fun x => (⟨D' x.1.1, (hDetIdentity_13 _).trans x.1.2⟩, x.2)
        left_inv := fun x => Prod.ext (Subtype.ext (hQParamNeZero _)) rfl
        right_inv := fun x => Prod.ext (Subtype.ext (hDD' _)) rfl }
    let u : Equiv.Perm (Fin r) := (e.trans mapDomainEqDegree).trans e.symm
    have hu : ∀ i, e (u i) = mapDomainEqDegree (e i) := fun i => by simp [u]
    have hMulEqMulLeMulOfNonnegLeft_3 : ∀ i k, σ (β i k) = β (u i) k := by
      intro i k
      have hmapImpl := H.mvPowerSeriesIdentity_4 ht (e i).1.2 σ hs hσ (hT _ (e i).1.2).1
        (hT _ ((hDetIdentity_14 _).trans (e i).1.2)).1
      simp only [β, hu]
      have h :=
        congrArg (MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 k)) hmapImpl
      rw [MvPowerSeries.coeff_map] at h
      exact h
    refine ⟨u, hMulEqMulLeMulOfNonnegLeft_3, fun ψ hψ => ⟨D ψ, (hDetIdentity_14 ψ).trans hψ, fun τ₁ τ₂ => ?_⟩⟩
    have hDetIdentity_9 : (D ψ).det = t := (hDetIdentity_14 ψ).trans hψ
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
    intro ψ g₁ g₂ τ₁ τ₂ hψ
    have hAnalyticAtEqContDiffAtImplicit : ψ.adjugate.det = t := adjugateEqT hψ
    constructor
    · have h1 := (hT _ (zModEqDet g₂ hψ)).2.2.2.2.2.2.1 τ₁ (g₂ • τ₂)
      have h2 := (hT ψ hψ).2.2.2.2.2.2.1 τ₁ τ₂
      simp only [hPowEqMatrix ψ hψ g₂] at h1
      exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)
    · have h1 := (hT ψ hψ).2.2.2.2.2.2.2.1 (g₁ • τ₁) τ₂
      have h2 := (hT _ (zModEqT g₁ hψ)).2.2.2.2.2.2.2.1 τ₁ τ₂
      have hadj : (ψ * g₁.1.map ((↑) : ℤ → ZMod p)).adjugate =
          (g₁⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ.adjugate := by
        rw [Matrix.adjugate_mul_distrib, zModAdjugate]
      simp only [hsmulImpl _ hAnalyticAtEqContDiffAtImplicit g₁, ← hadj] at h1
      exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)
  ·
    intro ψ s hψ hs
    obtain ⟨G₂, hG₂⟩ := H.mvPowerSeriesIdentity_5 hψ s hs
    have hSLeSubmoduleCompletion : S ψ = mvPowerSeriesSubring c ψ m₀ * G ψ := HasSumMvPowerSeriesCondition.isomorphicImpl (hT ψ hψ).1 (hG ψ hψ)
    refine ⟨subringInProof_48 p, G ψ * G₂, rfl, fun x => ?_⟩
    rw [hm ψ hψ, finsuppEqE, hSLeSubmoduleCompletion, hG₂]
    congr 2
    ring

end Corollaries
