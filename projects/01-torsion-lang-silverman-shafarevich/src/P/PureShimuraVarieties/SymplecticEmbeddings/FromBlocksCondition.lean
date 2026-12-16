import P.PureShimuraVarieties.SymplecticEmbeddings.FderivIdentityTgt
import P.SiegelModularVarieties.LieNormalizers.HasSumFintypeVecMulVec
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.ThetaGaloisAction
open Matrix Complex
variable {g : ℕ} {σ : ℂ ≃+* ℂ}

def FromBlocksCondition_3 : Prop := ∀ g, PrimesPminLogPminData fun L => ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
  σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ pNeEval g, ∃ τ' ∈ pNeEval g, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ y : idealMvPowerSeries_2 g → ℤ, σ (polynomialMvPolynomial τ fun i => (y i : ℚ) / L) =
      κ * polynomialMvPolynomial τ' fun i => ((((fromBlocks (k • 1) 0 0 1 : matrixSymplecticGroup g ℤ) *ᵥ y) i : ℤ) : ℚ) / L

theorem posOfMulPosRightHNEq {N N' : ℕ} (hN' : 0 < N') (hd : N ∣ N') {k : ℤ} (h : σ (ex (1 / N')) = ex (k / N')) :
    σ (ex (1 / N)) = ex (k / N) := by
  obtain ⟨e, rfl⟩ := hd
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_right hN').ne'
  have h2 : (e : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hN').ne'
  have := mulIdentity_220 h e
  convert this using 2
  · congr 1; push_cast; field_simp
  · push_cast; field_simp
theorem totalDegreeLeC (a b : ℤ) : ringHomEqSupport g a * ringHomEqSupport g b = ringHomEqSupport g (a * b) := by simp [ringHomEqSupport, fromBlocks_multiply, smul_smul, -zsmul_eq_mul, mul_comm]
theorem expSym_20 {N : ℕ} {a b : ℤ} (h : (a : ZMod N) = b) : expSym N (ringHomEqSupport g a) (ringHomEqSupport g b) := by
  have : matrixZMod N (a • (1 : Matrix (Fin g) (Fin g) ℤ)) = matrixZMod N (b • 1) := by rw [matrixZModEqZMod, matrixZModEqZMod, h]
  rw [subalgebraIffIdeal]; ext (i | i) (j | j)
  exacts [congrFun (congrFun this i) j, rfl, rfl, rfl]
theorem spectrumEqRange (k : ℤ) : (ringHomEqSupport g k)ᵀ * J (Fin g) ℤ * ringHomEqSupport g k = k • J (Fin g) ℤ := by
  simp [ringHomEqSupport, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, -zsmul_eq_mul]
theorem expSym_30 {N : ℕ} (hN : 0 < N) {k k' : ℤ} (h : σ (ex (1 / N)) = ex (k / N))
    (h' : σ.symm (ex (1 / N)) = ex (k' / N)) : expSym N (ringHomEqSupport g k * ringHomEqSupport g k') 1 := by
  rw [totalDegreeLeC, ← singleEqDiagonal_2]
  have := mulIdentity_220 h k'
  rw [mul_one_div, ← h', RingEquiv.apply_symm_apply] at this
  exact expSym_20 (zModEqB hN (by push_cast; rw [this, mul_comm (k : ℂ), mul_div_assoc]))
theorem equivNegEq (τ : Pt g) (y : idealMvPowerSeries_2 g → ℂ) : intermediateFieldInProof_2 τ (-y) = intermediateFieldInProof_2 τ y := by
  rw [intermediateFieldInProof_2, intermediateFieldInProof_2, ← (Equiv.neg _).tsum_eq]
  congr 1; ext n
  have e1 : (-y) ∘ .inl = -(y ∘ Sum.inl) := rfl
  have e2 : (-y) ∘ .inr = -(y ∘ Sum.inr) := rfl
  simp only [term, Equiv.neg_apply, e1, e2, map_neg, ← neg_sub', mulVec_neg, neg_dotProduct_neg]
theorem spanBoundIdentity_2 (M : ℕ) (τ : Pt g) (c : toLexInProof g M) : spanBound M τ c = intermediateFieldInProof_2 τ ((M : ℂ)⁻¹ • zeroLocusGt fun i => (c i : ℕ)) := by
  rw [← divEqInvMulAevalIdentityGt, spanBound]; simp
theorem addSubgroupMembership {M : ℕ} (hM : 0 < M) (m : idealMvPowerSeries_2 g → ℤ) : (M : ℂ) • (M : ℂ)⁻¹ • zeroLocusGt m ∈ addSubgroupInProof_5 (idealMvPowerSeries_2 g) := by
  rw [smul_inv_smul₀ (by exact_mod_cast hM.ne')]; exact addSubgroupMembership_2 m

theorem generalTypeLeAdjoin (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (hB : SubringBaseCondition) (hC : FromBlocksCondition_3) : FromBlocksUCondition := by
  intro g
  obtain ⟨M₁, p₁, hB⟩ := hB g 1 one_pos
  obtain ⟨M₂, p₂, hC⟩ := hC g
  refine ⟨M₁ * M₂, by positivity, fun M hM hd σ τ hτ => ?_⟩
  let Lv : ℕ → ℕ := fun n => M ^ 2 * n.factorial
  have hL : ∀ n, 0 < Lv n := fun n => by positivity
  have hL2 : ∀ n, 0 < 2 * Lv n ^ 2 := fun n => by have := hL n; positivity
  have hML : ∀ n, M ∣ Lv n := fun n => (dvd_pow_self M two_ne_zero).mul_right _
  have hlength : ∀ {a b}, a ≤ b → Lv a ∣ Lv b := fun h => Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_factorial h)
  have hPowIdentity_260 : ∀ {a b}, a ≤ b → 2 * Lv a ^ 2 ∣ 2 * Lv b ^ 2 := fun h =>
    Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (hlength h) 2)
  have hL1Impl : ∀ a, 2 * Lv a ∣ 2 * Lv a ^ 2 := fun a => Nat.mul_dvd_mul_left _ (dvd_pow_self _ two_ne_zero)
  choose k hk using fun n => existsNeZeroNe σ (hL2 n)
  have : ∀ n, ∃ t ∈ pNeEval g, ∃ s : ℂ, s ≠ 0 ∧ ∀ y, (Lv n : ℂ) • y ∈ addSubgroupInProof_5 (idealMvPowerSeries_2 g) →
      σ (intermediateFieldInProof_2 τ y) = s * intermediateFieldInProof_2 t (matrixInProof_8 (ringHomEqSupport g (k n)) *ᵥ y) := fun n => by
    obtain ⟨t, ht, s, hs, h⟩ := hC (Lv n) (hL n) (((Dvd.intro_left _ rfl).trans hd).trans (hML n)) σ (k n)
      (by exact_mod_cast hk n) τ hτ
    refine ⟨t, ht, s, hs, fun y ⟨m, hm⟩ => ?_⟩
    have := h m
    rwa [divEqInvMulAevalIdentityGt, divEqInvMulAevalIdentityGt, ← matrixIdentity_73, ← mulVec_smul, hm, inv_smul_smul₀ (by exact_mod_cast (hL n).ne')] at this
  choose t ht s hs hvImpl using this
  have : ∀ n, ∃ δ : matrixSymplecticGroup g ℤ, δᵀ * J (Fin g) ℤ * δ = J (Fin g) ℤ ∧ expSym (2 * Lv n) δ 1 ∧
      ∃ κ : ℂ, ∀ y, intermediateFieldInProof_2 (t (n + 1)) y = κ * intermediateFieldInProof_2 (t n) (matrixInProof_8 δ *ᵥ y) := fun n => by
    obtain ⟨-, 𝒯, B⟩ := hB (Lv n) (hL n) (((Dvd.intro _ rfl).trans hd).trans (hML n))
    obtain ⟨k', hk'⟩ := existsNeZeroNe σ.symm (hL2 n)
    have a : ∀ m, n ≤ m → ∀ z, (Lv n : ℂ) • z ∈ addSubgroupInProof_5 (idealMvPowerSeries_2 g) → σ (intermediateFieldInProof_2 τ (matrixInProof_8 (ringHomEqSupport g k') *ᵥ z)) = s m * intermediateFieldInProof_2 (t m) z :=
      fun m hm z hz => by
        obtain ⟨v, hv', e⟩ := (expSym_30 (hL2 n) (posOfMulPosRightHNEq (hL2 m) (hPowIdentity_260 hm) (hk m)) hk').matrixIdentity_175 dvd_rfl hz
        rw [hvImpl m _ (matrixMemAddSubgroup _ (addSubgroupMembership_3 (hlength hm) hz)), mulVec_mulVec, ← map_mul, e, map_one, one_mulVec,
          (subgroupGtArithmeticAction l1 (ht m)).mapsToIdentity hz hv']
    obtain ⟨γ, hγ, e⟩ := B.sep _ (ht (n + 1)) _ (ht n) ⟨s (n + 1) / s n, div_ne_zero (hs _) (hs _), funext fun c => by
      rw [Pi.smul_apply, spanBoundIdentity_2, spanBoundIdentity_2, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (hs n), mul_comm,
        ← a n le_rfl _ (addSubgroupMembership (hL n) _), a (n + 1) n.le_succ _ (addSubgroupMembership (hL n) _)]⟩
    obtain ⟨κ, -, h⟩ := arithmeticActionDistinct l1 l2Impl γ (ht (n + 1)) (aevalIdentityIdentity_15 l1 (B.idealIdentity_2 γ hγ))
    rw [← e] at h
    have hspImpl := SymplecticGroup.mem_iff'.1 γ.2
    rcases B.idealIdentity_2 γ hγ with c | c
    · exact ⟨γ.1, hspImpl, c, κ, h⟩
    · refine ⟨-γ.1, by simpa using hspImpl, subalgebraIffIdeal.2 (by rw [map_neg, subalgebraIffIdeal.1 c]; simp), κ, fun y => ?_⟩
      rw [map_neg, neg_mulVec, equivNegEq, h]
  choose δ d1 d2 κ d3 using this
  let P : ℕ → matrixSymplecticGroup g ℤ := fun n => n.rec 1 fun n p => p * δ n
  have P0 : P 0 = 1 := rfl
  have Ps : ∀ n, P (n + 1) = P n * δ n := fun n => rfl
  have colIdentityMemValuationSubring : ∀ n, (P n)ᵀ * J (Fin g) ℤ * P n = J (Fin g) ℤ ∧ ∃ c : ℂ, ∀ y, intermediateFieldInProof_2 (t n) y = c * intermediateFieldInProof_2 (t 0) (matrixInProof_8 (P n) *ᵥ y) :=
    fun n => by
      induction n with
      | zero => exact ⟨by simp [P0], 1, by simp [P0]⟩
      | succ n ih =>
        obtain ⟨a, c, b⟩ := ih
        refine ⟨?_, κ n * c, fun y => by rw [d3, b, Ps, map_mul, mulVec_mulVec, mul_assoc]⟩
        calc _ = (δ n)ᵀ * ((P n)ᵀ * J (Fin g) ℤ * P n) * δ n := by rw [Ps, transpose_mul]; simp only [mul_assoc]
          _ = _ := by rw [a, d1]
  let v : ℕ → matrixSymplecticGroup g ℤ := fun n => P n * ringHomEqSupport g (k n)
  have v1 : ∀ a b, a ≤ b → expSym (2 * Lv a) (v a) (v b) := fun a b h => by
    have h1 : matrixZMod (2 * Lv a) (P a) = matrixZMod (2 * Lv a) (P b) := by
      induction b, h using Nat.le_induction with
      | base => rfl
      | succ b h ih =>
        rw [Ps, map_mul, ← ih, subalgebraIffIdeal.1 ((d2 b).actionInProof (Nat.mul_dvd_mul_left 2 (hlength h))), map_one, mul_one]
    have h2 := (expSym_20 (g := g) (zModEqB (hL2 a) ((hk a).symm.trans (posOfMulPosRightHNEq (hL2 b) (hPowIdentity_260 h) (hk b))))).actionInProof (hL1Impl a)
    rw [subalgebraIffIdeal, map_mul, map_mul, h1, subalgebraIffIdeal.1 h2]
  have v2 : ∀ n y, (Lv n : ℂ) • y ∈ addSubgroupInProof_5 (idealMvPowerSeries_2 g) → σ (intermediateFieldInProof_2 τ y) = s 0 * intermediateFieldInProof_2 (t 0) (matrixInProof_8 (v n) *ᵥ y) := fun n => by
    obtain ⟨-, c, b⟩ := colIdentityMemValuationSubring n
    have a : ∀ y, (Lv n : ℂ) • y ∈ addSubgroupInProof_5 (idealMvPowerSeries_2 g) → σ (intermediateFieldInProof_2 τ y) = s n * c * intermediateFieldInProof_2 (t 0) (matrixInProof_8 (v n) *ᵥ y) := fun y hy => by
      rw [hvImpl n y hy, b, mulVec_mulVec, ← map_mul, mul_assoc]
    obtain ⟨-, 𝒯, B⟩ := hB M hM ((Dvd.intro _ rfl).trans hd)
    obtain ⟨T, hT, h0⟩ := B.aevalIdentity_3 τ hτ
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [B.card T hT]; positivity)
    replace h0 := Finset.prod_ne_zero_iff.1 h0 i hi
    rw [spanBoundIdentity_2, ← map_ne_zero σ] at h0
    have hy := addSubgroupMembership hM fun j => ((i j : ℕ) : ℤ)
    obtain ⟨w, hw, e⟩ := (v1 0 n n.zero_le).matrixIdentity_175 (N := M) (by simp [Lv]) hy
    have a1 := hvImpl 0 _ (addSubgroupMembership_3 (hML 0) hy)
    have a2 := a _ (addSubgroupMembership_3 (hML n) hy)
    rw [← one_mul (ringHomEqSupport g (k 0)), ← P0, e, (subgroupGtArithmeticAction l1 (ht 0)).mapsToIdentity (matrixMemAddSubgroup _ hy) hw] at a1
    rw [mul_right_cancel₀ (right_ne_zero_of_mul (a1 ▸ h0)) (a1.symm.trans a2)]
    exact a
  let ixImpl : ℕ → ℕ := fun N => if N = 2 * M ^ 2 then 0 else N
  have i1Impl : ∀ N, 0 < N → N ∣ 2 * Lv (ixImpl N) := fun N hN => by
    simp only [ixImpl]; split_ifs with h
    · simp [h, Lv]
    · exact ((Nat.dvd_factorial hN le_rfl).mul_left _).mul_left _
  refine ⟨t 0, fun N => v (ixImpl N), iffPosOfDvdOfPosCastNeZero.2 ⟨hτ, ht 0, fun N N' a b => ?_, fun N hN => ⟨k (ixImpl N),
    posOfMulPosRightHNEq (hL2 _) ((i1Impl N hN).trans (hL1Impl _)) (hk _), subalgebraIffIdeal.2 (congrArg _ ?_)⟩, s 0, hs 0,
    fun N N' a b y hy => v2 _ y (addSubgroupMembership_3 ?_ hy)⟩, k 0, by simp [ixImpl, v, P0, ringHomEqSupport], ?_⟩
  · rcases le_total (ixImpl N) (ixImpl N') with h | h
    · exact (v1 _ _ h).actionInProof (i1Impl N (Nat.pos_of_dvd_of_pos b a))
    · exact subalgebraIffIdeal.2 (subalgebraIffIdeal.1 ((v1 _ _ h).actionInProof (b.trans (i1Impl N' a)))).symm
  · calc _ = (ringHomEqSupport g (k (ixImpl N)))ᵀ * ((P (ixImpl N))ᵀ * J (Fin g) ℤ * P (ixImpl N)) * ringHomEqSupport g (k (ixImpl N)) := by
          simp only [v, transpose_mul, mul_assoc]
      _ = _ := by rw [(colIdentityMemValuationSubring _).1, spectrumEqRange]
  · exact (dvd_pow_self N two_ne_zero).trans (Nat.dvd_of_mul_dvd_mul_left two_pos (b.trans (i1Impl N' a)))
  · have := posOfMulPosRightHNEq (N := 2 * M ^ 2) (hL2 0) (Dvd.dvd.trans (by simp [Lv]) (hL1Impl 0)) (hk 0)
    exact_mod_cast this

theorem existsCoreCondition (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (h1 : FromBlocksUCondition) (τ τ' : Pt g) (u : ℕ → matrixSymplecticGroup g ℤ) (h : SrcTgtCoreConditionToRData σ τ τ' u) (N : ℕ) (hN : 0 < N)
    (τ₁ : Pt g) (hτ₁ : τ₁ ∈ pNeEval g) : ∃ τ₁' u₁, SrcTgtCoreConditionToRData σ τ₁ τ₁' u₁ ∧ CoreCondition N (u₁ N) (u N) := by
  obtain ⟨M₀, h0, h1⟩ := h1 g
  have hM : 0 < M₀ * N := by positivity
  have hM2 : 0 < 2 * (M₀ * N) ^ 2 := by positivity
  have hd : N ∣ 2 * (M₀ * N) ^ 2 := ((Dvd.intro_left _ rfl).trans (dvd_pow_self _ two_ne_zero)).mul_left _
  obtain ⟨s, v, m, k, e, hk⟩ := h1 _ hM (Dvd.intro _ rfl) σ τ h.src
  obtain ⟨s₁, v₁, m₁, k₁, e₁, hk₁⟩ := h1 _ hM (Dvd.intro _ rfl) σ τ₁ hτ₁
  obtain ⟨B, b1Impl, b2Impl, b3Impl⟩ := centerInvariant (subgroupGtArithmeticAction l1 h.src) (subgroupGtArithmeticAction l1 h.src) (subgroupGtArithmeticAction l1 m.tgt) (subgroupGtArithmeticAction l1 h.tgt)
    (iffPosOfDvdOfPosCastNeZero.1 m).2.2 (iffPosOfDvdOfPosCastNeZero.1 h).2.2 (A := 1) one_pos (by simp) (by simp)
  replace b1Impl : Bᵀ * J (Fin g) ℤ * B = J (Fin g) ℤ := by simpa using b1Impl
  obtain ⟨w, toSubmoduleInProof_3, hw⟩ := (iffPosOfDvdOfPosCastNeZero.1 m).2.2.fderivIdentity (subgroupGtArithmeticAction l1 m.tgt)
  obtain ⟨κ, -, hκ⟩ := (toSubmoduleInProof_3.trans (iffPosOfDvdOfPosCastNeZero.1 h).2.2).val
  have hχ := matrixMatrixIdentityEq_4 (subgroupGtArithmeticAction l1 m.tgt) (subgroupGtArithmeticAction l1 h.tgt) b1Impl (κ := κ) (by
    rintro y ⟨n, hn, hy⟩
    have c : 0 < 2 * n ^ 2 := by positivity
    have : expSym (2 * n ^ 2) (u (2 * n ^ 2) * w (2 * n ^ 2)) B := subalgebraIffIdeal.2 (by
      rw [map_mul, ← mul_one (u _), subalgebraIffIdeal.1 (b2Impl _ c), map_mul, mul_assoc, (hw _ c).2, mul_one])
    obtain ⟨z, hz, ez⟩ := this.matrixIdentity_175 dvd_rfl hy
    have := hκ n _ c dvd_rfl y hy
    rw [ez, (subgroupGtArithmeticAction l1 h.tgt).mapsToIdentity (matrixMemAddSubgroup _ hy) hz] at this
    simpa using this)
  refine ⟨_, _, (srcTgt l1 l2Impl g).1 _ _ _ _ _ _ _ m₁ (ringEquivGt l1 l2Impl ⟨B, SymplecticGroup.mem_iff'.2 b1Impl⟩ m₁.tgt hχ),
    subalgebraIffIdeal.2 ?_⟩
  have a := (expSym_20 (g := g) (zModEqB hM2 (a := k₁) (b := k) (by exact_mod_cast hk₁.symm.trans hk))).actionInProof hd
  rw [← mul_one (u N), subalgebraIffIdeal.1 (b2Impl N hN), map_mul, map_mul, subalgebraIffIdeal.1 (m.zModIdentity N _ hM2 hd), subalgebraIffIdeal.1 (m₁.zModIdentity N _ hM2 hd),
    e, e₁]
  exact congrArg _ (subalgebraIffIdeal.1 a)

theorem addEqInl (τ : Pt g) (y : idealMvPowerSeries_2 g → ℚ) (m : idealMvPowerSeries_2 g → ℤ) : polynomialMvPolynomial τ (fun i => y i + m i) =
    ex ((∑ j, ((y (.inl j) : ℂ) * m (.inr j) - y (.inr j) * m (.inl j) + m (.inl j) * m (.inr j))) / 2) * polynomialMvPolynomial τ y := by
  have : (fun i => ((y i + m i : ℚ) : ℂ)) = (fun i => (y i : ℂ)) + zeroLocusGt m := by ext i; simp [matrixMatrixEq]
  rw [inrIdentity_2, inrIdentity_2, this, intermediateFieldEqAevalIdentity, aevalIdentity_3, ← addEqMul, subringIdentityEqInl]
  congr 2
  simp only [dotProduct, matrixMatrixEq, Function.comp, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_comm (y _ : ℂ)]
  ring
theorem posOfMulPosLeftMulLtMulOfPosRight (M M' : ℕ) (h : 0 < M') (hd : M ∣ M') :
    (univSubgroup M : Set (Pt g → ℂ)) ⊆ univSubgroup M' ∧ adjoinLeSubmodule g M' ≤ adjoinLeSubmodule g M := by
  obtain ⟨e, rfl⟩ := hd
  have he := Nat.pos_of_mul_pos_left h
  let φ : toLexInProof g M → toLexInProof g (M * e) := fun c i => ⟨c i * e, Nat.mul_lt_mul_of_pos_right (c i).2 he⟩
  have hφ : ∀ τ, spanBound (M * e) τ ∘ φ = spanBound M τ := fun τ => by
    ext c; simp only [spanBound, Function.comp, φ]; congr 1; ext i
    push_cast; exact mul_div_mul_right _ _ (by exact_mod_cast he.ne')
  refine ⟨?_, Subgroup.closure_mono fun γ hγ τ hτ => ?_⟩
  · rintro f ⟨k, P, hP, -, rfl⟩
    exact ⟨k, MvPolynomial.rename φ P, hP.rename_isHomogeneous, fun _ => trivial, by
      simp only [MvPolynomial.eval_rename, hφ]⟩
  · obtain ⟨s, hs, h⟩ := hγ τ hτ
    exact ⟨s, hs, by rw [← hφ, ← hφ, h]; rfl⟩

end SiegelModularVarieties.ThetaGaloisAction
