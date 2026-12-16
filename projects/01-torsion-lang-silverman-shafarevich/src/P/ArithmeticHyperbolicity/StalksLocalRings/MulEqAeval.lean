import P.ArithmeticHyperbolicity.StalksLocalRings.ProdIff
import P.ArithmeticHyperbolicity.StalksLocalRings.DerivationIdentity
import P.ArithmeticHyperbolicity.StalksLocalRings.ChartIdentity

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : Model k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k}

theorem prodIff_6 {b₀ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.chartImpl b)}
    (ψ : subringInProof_109 Y b q →+* ℂ) {z : Fin n → K} {a : Fin n → ℕ} {l : Fin s}
    (hg : ∀ l, (g l).IsHomogeneous d) (hb : Y₀.chartImpl b₀ ≤ Y.chartImpl b)
    (hloc : LocalRingUnivCondition Y₀ Y g d b₀ b q z a l) :
    localRingInProof ψ (∏ i, z i ^ a i) ≠ 0 ↔ ∃ l', localRingInProof ψ (aevalInProof_9 Y₀ g d b₀ l') ≠ 0 := by
  obtain ⟨hz, -, hg0, hAevalEqMvPolynomial, hMaxEqIdeal⟩ := hloc
  have hLocalRingIdentity : (∏ i, z i ^ a i) / aevalInProof_9 Y₀ g d b₀ l ∈ Y.localRingImpl b q := hAevalEqMvPolynomial
  have hLocalRingIdentity_2 : ∀ l', aevalInProof_9 Y₀ g d b₀ l' / (∏ i, z i ^ a i) ∈ Y.localRingImpl b q := hMaxEqIdeal
  have hmem : ∀ l', aevalInProof_9 Y₀ g d b₀ l' ∈ Y.localRingImpl b q :=
    fun l' => wMemLocalRing Y b q (aevalMemChart_2 hg hb l')
  have hπ : (∏ i, z i ^ a i) ∈ Y.localRingImpl b q :=
    prodMemLocalRing _ fun i _ => powMemLocalRing (hz i).1 (a i)
  have hValueNeZero : (∏ i, z i ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hz i).2.1
  have hDivNeZeroDistinct : aevalInProof_9 Y₀ g d b₀ l ≠ 0 := div_ne_zero hg0 (pow_ne_zero _ (Y₀.x_ne b₀))
  constructor
  · intro h
    refine ⟨l, fun h0 => h ?_⟩
    have he : (∏ i, z i ^ a i) = (∏ i, z i ^ a i) / aevalInProof_9 Y₀ g d b₀ l * aevalInProof_9 Y₀ g d b₀ l :=
      (div_mul_cancel₀ _ hDivNeZeroDistinct).symm
    rw [he, localRingIdentity ψ hLocalRingIdentity (hmem l), h0, mul_zero]
  · rintro ⟨l', h⟩ h0
    refine h ?_
    have he : aevalInProof_9 Y₀ g d b₀ l' = aevalInProof_9 Y₀ g d b₀ l' / (∏ i, z i ^ a i) * ∏ i, z i ^ a i :=
      (div_mul_cancel₀ _ hValueNeZero).symm
    rw [he, localRingIdentity ψ (hLocalRingIdentity_2 l') hπ, h0, mul_zero]

variable {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem mulEqAeval_6 [Algebra k ℂ] [CharZero k] (hS : UltrafilterTendstoTendstoCharZero Y₀ Y g d n b₀)
    (D : ModelMvPolynomialDualIsHomogeneous Y₀ Y g d b₀) {y : Fin (Y.M + 1) → ℂ}
    (hy : ∀ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e → aeval Y.x G = 0 →
      aeval y G = 0) {b : Fin (Y.M + 1)} (hb : y b ≠ 0) :
    ∃ (A : Matrix (Fin D.R) (Fin (n + 1)) ℂ) (Q : Matrix (Fin (n + 1)) (Fin D.P) ℂ)
      (W : Matrix (Fin (n + 1)) (Fin (Y.M + 1)) ℂ) (L : Matrix (Fin (n + 1)) (Fin D.R) ℂ)
      (Q' : Matrix (Fin D.P) (Fin (n + 1)) ℂ), L * A = 1 ∧ Q * Q' = 1 ∧
      (∀ i l, aeval y (D.σ i l) = y b ^ D.e * (A * W) i l) ∧
      (∀ i c, aeval y (D.θ i c) = y b ^ (D.e + D.kf) * (A * Q) i c) ∧
      (∀ c, aeval y (D.u c) = y b ^ (D.kf + 1) * Q 0 c) ∧
      (∀ l, W 0 l = y l / y b) ∧
      (LinearIndependent ℂ (fun m : Fin (n + 1) => fun l => W m l) ↔
        ∃ L, aeval y (D.B L) ≠ 0) := by
  classical
  obtain ⟨φ, hφ⟩ := aevalIdentity_225 Y hy hb
  have hkerImpl : RingHom.ker φ ≠ ⊤ := by
    intro h
    have h1 : (1 : Y.chartImpl b) ∈ RingHom.ker φ := h ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨I, hIsMaximalEqIdeal_2, hIle⟩ := Ideal.exists_le_maximal _ hkerImpl
  let q : PrimeSpectrum (Y.chartImpl b) := ⟨I, hIsMaximalEqIdeal_2.isPrime⟩
  obtain ⟨ψ, hψ⟩ := chartIdentity_8 Y φ q hIle
  obtain ⟨z, a, l₀, hloc⟩ := hS.powerSeriesEqMvPolynomial b q hIsMaximalEqIdeal_2
  obtain ⟨TrdegOverCondition, v, hDz, hMem_2, hvImpl, -, ht, hreg⟩ :=
    derivationIdentity_29 hS.trdeg hloc
  have ht' : ∀ m, ∃ t : Y.chartImpl b, t ∉ q.asIdeal ∧ (t : K) • v m ∈ submoduleChart_4 Y₀ Y g d b₀ b := ht
  have hIdealEqBy_3 : ∀ w ∈ submoduleChart_4 Y₀ Y g d b₀ b, ∀ m, v.repr w m ∈ Y.localRingImpl b q := hreg
  have hz : ∀ i, z i ∈ Y.localRingImpl b q := fun i => (hloc.1 i).1
  have hunit : ∀ t : Y.chartImpl b, t ∉ q.asIdeal → localRingInProof ψ t ≠ 0 := by
    intro t cardLeOfAddLeRight h
    rw [localRingIdentity_4 ψ hψ] at h
    exact cardLeOfAddLeRight (hIle (RingHom.mem_ker.mpr h))
  have hptImpl : ∀ (F : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), F.IsHomogeneous e →
      aeval y F = y b ^ e * localRingInProof ψ (aeval Y.x F / Y.x b ^ e) := by
    intro F e hF
    rw [aevalEqPow_5 Y hb hφ hF ⟨_, aevalMemChart_3 Y b hF⟩ rfl,
      ← localRingIdentity_4 ψ hψ]
  have infinitePlaceInProof_41 : ∀ l, localRingInProof ψ (Y.x l / Y.x b) = y l / y b := by
    intro l
    have h := localRingIdentity_4 ψ hψ ⟨_, chartMembership Y b l⟩
    rw [hφ (X l) _ (by simp)] at h
    simpa using h
  have hP := reprMemLocalRing D b hIdealEqBy_3
  have hQ := dualMemLocalRing D b ht'
  have hG := localRingMembership_5 b ht'
  choose hEvalEqBy eNNRealOfReal_9 continuousLinearMapProj_2 hAevalDistinct using chartIdentity_2 D b ht'
  obtain ⟨spanInsert, normAddLe, hR⟩ := chartIdentity_5 D b hIdealEqBy_3
  choose rR hrR using hR
  let A : Matrix (Fin D.R) (Fin (n + 1)) ℂ :=
    Matrix.of fun i m => localRingInProof ψ (v.repr (derivationCarrier_2 D b i) m)
  let Q : Matrix (Fin (n + 1)) (Fin D.P) ℂ :=
    Matrix.of fun m c => localRingInProof ψ (dualInProof_74 D b c (v m))
  let W : Matrix (Fin (n + 1)) (Fin (Y.M + 1)) ℂ :=
    Matrix.of fun m l => localRingInProof ψ (arithmeticHyperbolic_3 (v m) (Y.x l) / Y.x b)
  let L : Matrix (Fin (n + 1)) (Fin D.R) ℂ :=
    Matrix.of fun m i => localRingInProof ψ (continuousLinearMapProj_2 m i) / localRingInProof ψ (hEvalEqBy m)
  let Q' : Matrix (Fin D.P) (Fin (n + 1)) ℂ :=
    Matrix.of fun c m => localRingInProof ψ (rR m c) / localRingInProof ψ spanInsert
  refine ⟨A, Q, W, L, Q', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext m m'
    have h1 := congrArg (localRingInProof ψ) (hAevalDistinct m m')
    rw [localRingIdentity_5 ψ _ fun i _ =>
      mulMemLocalRing (wMemLocalRing Y b q (continuousLinearMapProj_2 m i).2) (hP i m')] at h1
    have h2 : (L * A) m m' = (∑ i, localRingInProof ψ ((continuousLinearMapProj_2 m i : K) * v.repr (derivationCarrier_2 D b i) m')) /
        localRingInProof ψ (hEvalEqBy m) := by
      simp only [L, A, Matrix.mul_apply, Matrix.of_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [localRingIdentity ψ (wMemLocalRing Y b q (continuousLinearMapProj_2 m i).2) (hP i m')]
      ring
    rw [h2, h1, Matrix.one_apply]
    split_ifs with h
    · exact div_self (hunit _ (eNNRealOfReal_9 m))
    · rw [localRingEqZero, zero_div]
  · ext m' m
    have h1 := congrArg (localRingInProof ψ) (hrR m m')
    rw [localRingIdentity_5 ψ _ fun c _ =>
      mulMemLocalRing (wMemLocalRing Y b q (rR m c).2) (hQ c m')] at h1
    have h2 : (Q * Q') m' m = (∑ c, localRingInProof ψ ((rR m c : K) * dualInProof_74 D b c (v m'))) /
        localRingInProof ψ spanInsert := by
      simp only [Q, Q', Matrix.mul_apply, Matrix.of_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [localRingIdentity ψ (wMemLocalRing Y b q (rR m c).2) (hQ c m')]
      ring
    rw [h2, h1, Matrix.one_apply]
    split_ifs with h
    · exact div_self (hunit _ normAddLe)
    · rw [localRingEqZero, zero_div]
  · intro i l
    rw [hptImpl _ _ (D.isHomogeneousInProof_13 i l), aevalEqRepr_2 D b i l (v := v),
      localRingIdentity_5 ψ _ fun m _ => mulMemLocalRing (hP i m) (hG m l)]
    simp only [A, W, Matrix.mul_apply, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun m _ => localRingIdentity ψ (hP i m) (hG m l)
  · intro i c
    rw [hptImpl _ _ (D.isHomogeneousInProof_23 i c), aevalEqRepr D b i c (v := v),
      localRingIdentity_5 ψ _ fun m _ => mulMemLocalRing (hP i m) (hQ c m)]
    simp only [A, Q, Matrix.mul_apply, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun m _ => localRingIdentity ψ (hP i m) (hQ c m)
  · intro c
    rw [hptImpl _ _ (D.isHomogeneousInProof_19 c), aevalEqDual D b hvImpl c]
    rfl
  · intro l
    simp only [W, Matrix.of_apply]
    rw [derivationCarrierEq b hvImpl l, infinitePlaceInProof_41]
  · have hζ : ∀ j, smoothTransitionLog z a j ∈ Y.localRingImpl b q := by
      intro j
      unfold smoothTransitionLog
      split_ifs
      · exact hz j
      · exact localRingMembership_3
    have mulLeAdd : (fun m : Fin (n + 1) => fun l => W m l) = fun m =>
        (Fin.cons 1 (fun j => localRingInProof ψ (smoothTransitionLog z a j)) : Fin (n + 1) → ℂ) m •
          (Fin.cons (fun l => y l / y b) (fun j l => localRingInProof ψ (TrdegOverCondition j (Y.x l / Y.x b))) :
            Fin (n + 1) → Fin (Y.M + 1) → ℂ) m := by
      funext m l
      induction m using Fin.cases with
      | zero =>
        simp only [W, Matrix.of_apply, Fin.cons_zero, one_smul]
        rw [derivationCarrierEq b hvImpl l, infinitePlaceInProof_41]
      | succ j =>
        simp only [W, Matrix.of_apply, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
        rw [succEqMul b hvImpl j l, localRingIdentity ψ (hζ j)
          (hMem_2 j _ (wMemLocalRing Y b q (chartMembership Y b l)))]
    have hAlgebraicIndependentGt_2 : LinearIndependent ℂ (Fin.cons (fun l => y l / y b)
        (fun j l => localRingInProof ψ (TrdegOverCondition j (Y.x l / Y.x b))) : Fin (n + 1) → Fin (Y.M + 1) → ℂ) :=
      linearIndependentCons_2 b (div_self hb)
        (fun j => by rw [div_self (Y.x_ne b), Derivation.map_one_eq_zero, localRingEqZero])
        (linearIndependentGtAdd ψ hunit hDz hMem_2 hz)
    rw [mulLeAdd, linearIndependentIff_4 hAlgebraicIndependentGt_2, Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ne_eq, one_ne_zero, not_false_eq_true, true_and]
    have hmono := prodIff_4 ψ (a := a) hz
    simp only [ne_eq] at hmono
    rw [hmono]
    have hbdImpl := prodIff_6 ψ hS.homogeneous (hS.boxIdentity_2 b) hloc
    simp only [ne_eq] at hbdImpl
    rw [hbdImpl]
    have hB : ∀ L, aeval y (D.B L) =
        y b ^ D.eB * localRingInProof ψ (aeval Y.x (D.B L) / Y.x b ^ D.eB) := fun L => hptImpl _ _ (D.isHomogeneousInProof_17 L)
    have hfunImpl : (fun L => (Y.x b ^ D.eB)⁻¹ • D.β L) =
        fun L => aeval Y.x (D.B L) / Y.x b ^ D.eB := by
      funext L
      rw [D.hAevalIdentity_3, smul_eq_mul, div_eq_inv_mul]
    have hspanImpl : submoduleChart_2 Y₀ Y g d (b₀ b) b = Submodule.span (Y.chartImpl b)
        (Set.range fun L => aeval Y.x (D.B L) / Y.x b ^ D.eB) := by
      rw [D.hSubmoduleChartIdentity b, hfunImpl]
    constructor
    · rintro ⟨l', hl'⟩
      by_contra hcon
      push Not at hcon
      apply hl'
      have hmem : aevalInProof_9 Y₀ g d (b₀ b) l' ∈ submoduleChart_2 Y₀ Y g d (b₀ b) b :=
        Submodule.subset_span ⟨l', rfl⟩
      rw [hspanImpl] at hmem
      refine localRingEqZero_2 ψ (fun L => aevalMemChart_3 Y b (D.isHomogeneousInProof_17 L))
        (fun L => ?_) hmem
      have := hcon L
      rw [hB L] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hb)
    · rintro ⟨L, hL⟩
      by_contra hcon
      push Not at hcon
      apply hL
      have hmem : aeval Y.x (D.B L) / Y.x b ^ D.eB ∈ submoduleChart_2 Y₀ Y g d (b₀ b) b := by
        rw [hspanImpl]
        exact Submodule.subset_span ⟨L, rfl⟩
      rw [hB L, localRingEqZero_2 ψ
        (fun l' => aevalMemChart_2 hS.homogeneous (hS.boxIdentity_2 b) l') hcon hmem, mul_zero]

end Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory
