import P.MumfordTateHeights.ThetaFunctions.CardMembershipHcomap
import P.SiegelThetaBounds.IntegralClosureBounds.MonMultiset
import P.SiegelThetaBounds.ThetaCharacteristics.StatementEqProofType2
import P.MumfordTateHeights.EffectiveLieBounds.ExtNatAdd
import P.SiegelThetaBounds.ThetaNullValues.NatAddPure

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.K
open Matrix Complex SiegelModularVarieties
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 mvPolynomialPolynomial_3 relIndexIdentity matrixInProof_49 CardSubalgebraCondition)
open OptimalSubvarieties.ThetaValueBounds (polynomialMvPolynomial_3 dNotMemAdjoin MatrixSubmoduleArithmeticAction)
open SiegelModularVarieties.IntegralClosureBounds (PbImpl)
variable {g r M : ℕ}

theorem elimCard_10 : EffectiveLieBounds.SubmoduleSublatticeSubCondition := by
  rintro ⟨-, -, -, -, -, ⟨-, -, -, good, submoduleInProof_8, gc⟩, -, continuousLinearMapInProof, -⟩ g
  obtain ⟨M₀, p, h⟩ := good g
  refine ⟨M₀, p, fun M hM matrixInProof_35 r T k σ ⟨hT, _, hz, hk⟩ hσ => ?_⟩
  obtain ⟨c, 𝒯, G⟩ := h M hM matrixInProof_35
  have B := submoduleInProof_8 g r M c 𝒯 G
  obtain ⟨T₁, u, m, -, -, s, s0, hs⟩ := gc g r M hM G.overSpec σ (by
    rw [SiegelModularVarieties.InrInlCondition.mvPolynomialEqPow, map_pow]; exact congrArg (· ^ 4) (hσ _ hz)) T hT
  obtain ⟨c₀, n0⟩ := (B.off T hT).2 none
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, e⟩ := B.sep T₁ m.tgt T hT ⟨_, div_ne_zero n0 (mul_ne_zero s0 n1), funext fun c => by
    have := hσ _ (hk c (none, c₀))
    rw [map_div₀, div_eq_div_iff n1 n0] at this
    rw [hs, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : submoduleAddSubmonoid (g + r), baseVarInProof ε ∧ CoreCondition (2 * M) (coeffMembership ε.1) 1 ∧ arithmeticActionImpl γ.1 T₁ = arithmeticActionImpl ε.1 T₁ := by
    obtain a | ⟨rfl, a⟩ := (B.idealIdentity_2 γ hγ).1
    · exact ⟨γ, ((B.mem γ).1 hγ).1, a, rfl⟩
    · exact ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, fun j => j.elim0, InrInlCondition.coreCondition_18 a, (InrInlCondition.arithmeticActionIdentity_11 _ _).symm⟩
  have prodEqMul : SrcTgtPureClsData σ T (arithmeticActionImpl ε.1 T₁) fun N => ε.1 * u N := ((continuousLinearMapInProof g r).1 _ _ _ _ m).2.1 _ _ _
    ((continuousLinearMapInProof g r).2 ε e0 (colIdentityMemValuationSubring.coreCondition (G.maxIdentity.2.1.mul_left 2) e1) T₁ m.tgt)
  exact ⟨_, (e.trans e2).symm ▸ prodEqMul⟩

theorem finrankIdentityEqAdd (b1Impl : B1Impl) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) {N : ℕ} (hN : 0 < N) (x : idealMvPowerSeries_2 g → ℤ) (m : Fin r → ℤ) :
    polynomialMvPolynomial_3 T (ThetaFunctions.finrankIdentity N x) m = linearIndependentEqInl T fun i => ((inrGtEqMatrix x + up (-(N : ℤ) • m) : LtImpl (g + r)) i : ℚ) / N := by
  have inlInr_2 : (N : ℚ) ≠ 0 := by positivity
  have := ((b1Impl g r).1 T hT).1 (fun i => x i / N) 0 fun l => m l
  simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Pi.zero_apply, Rat.cast_zero] at this
  rw [show (fun _ : Fin r => (0 : ℂ)) = 0 from rfl, add_zero] at this
  refine this.symm.trans (congrArg (linearIndependentEqInl T) (aEqB_19 (fun i => by simp [e3Impl, up]) (fun i => by simp [e3Impl, up])
    (fun i => by simp [e3Impl, up]) fun i => ?_))
  simp [e3Impl, up]; field_simp

theorem addIdentity_435 {q : ℕ} (hq : 0 < q) (N : ℕ) (T : Pt (g + r)) (a : LtImpl (g + r)) :
    (linearIndependentEqInl T fun i => (a i : ℚ) / N) = linearIndependentEqInl T fun i => (((q : ℤ) • a : LtImpl (g + r)) i : ℚ) / (q * N : ℕ) := by
  have : (q : ℚ) ≠ 0 := by positivity
  congr 1; funext i
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [mul_div_mul_left _ _ this]

theorem valueNeZero_286 (h4 : 4 ∣ M) (hM : 0 < M) (c₀ : toLexInProof g M) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r)
    (n0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) (o : Ox r) (m : LtImpl g) : ∃ c : toLexInProof g M, SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialSubringCondition m c ∧ OptimalSubvarieties.co M T (o, c) ≠ 0 := by
  obtain ⟨q, hq⟩ := h4
  have S := matrixInProof_318 InrInlCondition.castNeZeroNe_4 (Nat.mul_pos hM one_pos) c₀ hT n0
  obtain ⟨e, he⟩ := S.nz ((-(4 * (M * (1 : ℕ))) : ℤ) • up (sigmaInProof o) + (M : ℤ) • inrGtEqMatrix m)
  have : ∀ i, ∃ (c : Fin 4) (k : ℤ), m i + 2 * e i = (c : ℕ) + 4 * k := fun i =>
    ⟨⟨((m i + 2 * e i) % 4).toNat, by omega⟩, (m i + 2 * e i) / 4, by simp only; omega⟩
  choose c k h using this
  have hq' : (M : ℤ) = 4 * q := by exact_mod_cast hq
  let c' : toLexInProof g M := fun i => ⟨q * c i, (Nat.mul_lt_mul_of_pos_left (Fin.is_lt _) (by omega)).trans_eq (by omega)⟩
  have hc : ∀ i, ((c' i : ℕ) : ℤ) = q * (c i : ℕ) := fun i => Nat.cast_mul _ _
  refine ⟨c', fun i => ⟨e i - 2 * k i, by rw [hc, hq']; linear_combination (-4 * q : ℤ) * h i⟩, fun z => he ?_⟩
  have := S.mapsToIdentity ((-(4 * (M * (1 : ℕ))) : ℤ) • up (sigmaInProof o) + (4 * (1 : ℕ) : ℤ) • inrGtEqMatrix fun i => ((c' i : ℕ) : ℤ)) k
  rw [sigmaIdentity_2 hM one_pos, F.totalDegreeEqAeval, z, zero_div, mul_zero] at this
  refine Eq.trans (congrArg _ ?_) this
  simp only [add_assoc, ← mapSmulElim, ← inrGtIdentity]
  congr 2; funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc]; push_cast
  rw [hq']; linear_combination (4 * q : ℤ) * h i

theorem vIdentity_3 (h4 : 4 ∣ M) (hM : 0 < M) (c₀ : toLexInProof g M) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r)
    (n0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) : ∃ U, ExpConditionInlCondition U ∧ ∀ c ∈ U, OptimalSubvarieties.co M T c ≠ 0 := by
  classical
  choose f f1 f2 using fun e => valueNeZero_286 h4 hM c₀ hT n0 none (relIndexIdentity e)
  refine ⟨Finset.univ.filter fun c => OptimalSubvarieties.co M T c ≠ 0, ⟨⟨Finset.univ.image f, ⟨?_, fun a => ?_⟩, fun c hc => ?_⟩,
    fun o => (valueNeZero_286 h4 hM c₀ hT n0 o 0).imp fun c h => by simpa using h.2⟩, fun c hc => (Finset.mem_filter.1 hc).2⟩
  · rw [Finset.card_image_of_injective _ fun e e' h => funext fun i => Fin.ext ?_]
    · simp [pow_add, ← mul_pow]
    · obtain ⟨k, hk⟩ := f1 e i
      obtain ⟨k', hk'⟩ := f1 e' i
      rw [h] at hk
      have : relIndexIdentity e i - relIndexIdentity e' i = 2 * (k' - k) := mul_left_cancel₀ (Nat.cast_ne_zero.2 hM.ne' : (M : ℤ) ≠ 0)
        (by linear_combination hk' - hk)
      have a := (e i).2
      have b := (e' i).2
      simp only [relIndexIdentity] at this
      omega
  · refine ⟨_, Finset.mem_image_of_mem f (Finset.mem_univ fun i => ⟨(a i % 2).toNat, by omega⟩), fun i => ?_⟩
    obtain ⟨k, hk⟩ := f1 (fun i => ⟨(a i % 2).toNat, by omega⟩) i
    have : relIndexIdentity (fun i => (⟨(a i % 2).toNat, by omega⟩ : Fin 2)) i = a i - 2 * (a i / 2) := by simp only [relIndexIdentity]; omega
    exact ⟨k - a i / 2, by rw [this] at hk; linear_combination hk⟩
  · obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hc
    simpa using f2 e

theorem sumLeCard_10 {Γ ι : Type} [LinearOrderedCommGroupWithZero Γ] {ν : ℂ →*₀ Γ} {t γ : Γ} (h : MatrixSubmoduleArithmeticAction ν t) (s : Finset ι)
    {f : ι → ℂ} (hf : ∀ i, ν (f i) ≤ γ) : ν (∑ i ∈ s, f i) ≤ t ^ s.card * γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact (h.2 _ _).trans (mul_le_mul' le_rfl (max_le ((hf i).trans (le_mul_of_one_le_left' (one_le_pow₀ h.1))) ih))

theorem submoduleInProof_497 : ThetaValueBounds.SubmoduleMatrixSubmoduleCondition := by
  rintro ⟨-, -, -, -, -, ⟨-, b1Impl, -⟩, -⟩ tr - g
  obtain ⟨e, gb⟩ := addBound_74 InrInlCondition.castNeZeroNe_4 tr
  refine ⟨(Fintype.card (idealMvPowerSeries_2 g → Fin 2) + (g + 1)) * e, fun r M h4 hM T hT c₀ n0 N n x m hN hm Γ _ ν t hp => ?_⟩
  rw [← (((b1Impl g r).1 T hT).2.2.2 M (none, c₀)).2] at n0 ⊢
  obtain ⟨p, hR⟩ := @Finite.exists_max _ _ _ ⟨(0, (none, c₀), (none, c₀))⟩ _
    fun p : Fin 2 × elimAddCases g r M × elimAddCases g r M => ν (![1, 1 / 2] p.1 * rtImpl (OptimalSubvarieties.co M T) p.2)
  obtain ⟨R, eRImpl⟩ : ∃ R, R = ν (![1, 1 / 2] p.1 * rtImpl (OptimalSubvarieties.co M T) p.2) := ⟨_, rfl⟩
  rw [← eRImpl] at hR
  have tendstoGtAtTop : ∀ a b, ν (OptimalSubvarieties.co M T a / OptimalSubvarieties.co M T b) ≤ R := fun a b => (congrArg ν (one_mul _).symm).trans_le (hR (0, a, b))
  have r1 : 1 ≤ R := by have := tendstoGtAtTop (none, c₀) (none, c₀); rwa [div_self n0, map_one] at this
  have r2 : ν (1 / 2) ≤ R := (congrArg ν (by simp [rtImpl, n0])).trans_le (hR (1, (none, c₀), (none, c₀)))
  have analyticAtInProof : 0 < M * N := Nat.mul_pos hM hN
  have := (gb g r M c₀ h4 hM T hT n0 N hN Γ ν ⊤ (R ^ g * t ^ Fintype.card (idealMvPowerSeries_2 g → Fin 2)) R
    (one_le_mul (one_le_pow₀ r1) (one_le_pow₀ hp.1)) r1 (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * N) ^ 2) (by positivity)).1 (by
      rw [← map_pow, matrixEqM analyticAtInProof, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ν (f i)
      refine ⟨i, ?_⟩
      rw [show x = (1 / 2) ^ g * ∑ i, f i by rw [← e, ← mul_assoc, ← mul_pow]; simp, map_mul, map_pow, mul_assoc]
      exact mul_le_mul' (pow_le_pow_left' r2 g) (sumLeCard_10 hp _ hi)) (fun a => by
      obtain ⟨m, hm⟩ := (matrixInProof_318 InrInlCondition.castNeZeroNe_4 analyticAtInProof c₀ hT n0).nz a
      exact ⟨(2 : ℤ) • m, (map_ne_zero ν).2 (by rwa [mapSmulElim, ← mul_smul, mul_comm _ (2 : ℤ)])⟩) (fun c => tendstoGtAtTop _ _)
    ((vIdentity_3 h4 hM c₀ hT n0).imp fun U h => ⟨h.1, fun c hc => le_of_eq_of_le (by
      rw [← map_mul, F.totalDegreeEqAeval, div_mul_div_cancel₀ (h.2 c hc), div_self n0, map_one]) (mul_le_mul' (tendstoGtAtTop (none, c₀) c) le_rfl)⟩)
    ((M : ℤ) • ((4 : ℕ) : ℤ) • (inrGtEqMatrix x + up (-(N : ℤ) • m))) n (inrLeMul M (by
      simp only [Pi.smul_apply, Pi.add_apply, inrEqZero_3, up, Sum.elim_inr, Fin.addCases_right, zero_add, smul_eq_mul, abs_mul,
        abs_neg, Nat.abs_cast, ← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)) (by norm_num)))).1
  rw [mulIdentity_173 hM, InrInlCondition.mulIdentity_432, ← addIdentity_435 four_pos, ← finrankIdentityEqAdd b1Impl hT hN, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul,
    ← pow_mul, mul_comm] at this
  refine Finset.sup_le fun i _ => ?_
  rw [Subsingleton.elim i 0, mul_assoc]
  refine this.trans (mul_le_mul' (pow_le_pow_right₀ hp.1 (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    ((pow_le_pow_right₀ r1 (Nat.mul_le_mul_right _ (Nat.le_add_left _ (Fintype.card (idealMvPowerSeries_2 g → Fin 2))))).trans ?_))
  rw [eRImpl, ← map_pow]
  exact Finset.le_sup (f := fun p : Fin 2 × elimAddCases g r M × elimAddCases g r M => ν ((![1, 1 / 2] p.1 * rtImpl (OptimalSubvarieties.co M T) p.2) ^ _))
    (Finset.mem_univ p)

open Classical in
def fderivEqAdd {K : ℕ} (d : idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r) → Fin K) (a : LtImpl (g + r)) : LtImpl (g + r) := fun i =>
  if ∃ j, i = .inr (Fin.natAdd g j) then a i else ((Matrix.of fun i j => ((d (i, j)).1 : ℤ)) *ᵥ a) i

theorem subIdentity_137 {K : ℕ} (K0 : 0 < K) {A : matrixSymplecticGroup (g + r) ℤ}
    (row : ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) :
    ∃ d : idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r) → Fin K, ∀ a, (∀ i, (K : ℤ) ∣ (A *ᵥ a) i - fderivEqAdd d a i) ∧ InrInlCondition.evalGtIdentity (A *ᵥ a) = InrInlCondition.evalGtIdentity (fderivEqAdd d a) := by
  have b0Impl : ∀ x : ℤ, 0 ≤ x % K := fun x => Int.emod_nonneg _ (by positivity)
  refine ⟨fun p => ⟨(A p.1 p.2 % K).toNat, (Int.toNat_lt (b0Impl _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩,
    fun a => ⟨fun i => ?_, (InrInlCondition.singleOneDotProductEquivPermEq row a).trans (funext fun j => (if_pos ⟨j, rfl⟩).symm)⟩⟩
  rw [fderivEqAdd]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    exact ⟨0, by rw [mul_zero, sub_eq_zero]; exact congrFun (InrInlCondition.singleOneDotProductEquivPermEq row a) j⟩
  · refine OfAssociativeAlgebraOfAssociativeTheory.subDivisibility_4 (fun i j => ?_) a i
    rw [Matrix.sub_apply, of_apply, Int.toNat_of_nonneg (b0Impl _)]
    exact Int.dvd_self_sub_emod

theorem submoduleInProof_393 : ThetaValueBounds.ExtSubmoduleFieldCondition_5 := by
  rintro ⟨-, -, -, -, -, ⟨-, b1Impl, -⟩, -⟩ g r M hM
  classical
  obtain ⟨c, hc⟩ := ((PbImpl.const 2).mul (PbImpl.idImpl.pow 2)).mul (((PbImpl.const 2).mul (((PbImpl.const M).mul PbImpl.idImpl).pow 2)).pow
    (Fintype.card (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r))))
  refine ⟨c, fun T k _ N 𝓜 hN mk => ?_⟩
  have hT := (mk (RingEquiv.refl ℂ) fun _ _ => rfl).choose_spec.src
  have analyticAtInProof : 0 < M * N := Nat.mul_pos hM hN
  have p2 : 0 < 2 * N ^ 2 := by positivity
  have : NeZero (2 * N ^ 2) := ⟨p2.ne'⟩
  have pr := OfAssociativeAlgebraOfAssociativeTheory.isPrimitiveRoot p2
  let s : LtImpl (g + r) → ℂ := fun a => linearIndependentEqInl T fun i => (a i : ℚ) / (M * N : ℕ)
  let κ := toLexInProof g M × (idealMvPowerSeries_2 g → Fin (2 * N ^ 2)) × 𝓜
  let a₁ : κ → LtImpl (g + r) := fun p => (M : ℤ) • (inrGtEqMatrix (fun i => ((p.2.1 i : ℕ) : ℤ)) + up (-(N : ℤ) • p.2.2.1))
  let a₀ : κ → LtImpl (g + r) := fun p => (N : ℤ) • InrInlCondition.elimAddCases_2 (none, p.1)
  obtain ⟨k', fd, le, rk, mem⟩ := ThetaFunctions.pairEqBase ThetaFunctions.finBasisUniv k (Option κ)
    (fun o => o.elim (ex (1 / (2 * N ^ 2 : ℕ))) fun p => s (a₁ p) / s (a₀ p))
    (Finset.univ.image fun (d : Fin (2 * N ^ 2) × (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r) → Fin (2 * (M * N) ^ 2))) o =>
      o.elim (ex (1 / (2 * N ^ 2 : ℕ)) ^ d.1.1) fun p => s (fderivEqAdd d.2 (a₁ p)) / s (fderivEqAdd d.2 (a₀ p))) fun σ hσ => by
    obtain ⟨u, m⟩ := mk σ hσ
    obtain ⟨z, z0, hz⟩ := m.val
    obtain ⟨d, hd⟩ := subIdentity_137 (K := 2 * (M * N) ^ 2) (by positivity) (m.row (2 * (M * N) ^ 2))
    have e : ∀ a, σ (s a) = z * s (fderivEqAdd d a) := fun a =>
      (hz _ _ (by positivity) dvd_rfl a).trans (congrArg _ (InrInlCondition.statement_eq_proof_type hT.1 analyticAtInProof (hd a).1 (hd a).2))
    obtain ⟨i, hi, condInr⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ (ex (1 / (2 * N ^ 2 : ℕ)))) (by
      rw [← map_pow, pr.pow_eq_one, map_one])
    refine Finset.mem_image.2 ⟨(⟨i, hi⟩, d), Finset.mem_univ _, funext fun o => ?_⟩
    cases o with
    | none => exact condInr
    | some p => simp only [Option.elim_some]; rw [map_div₀, e, e, mul_div_mul_left _ _ z0]
  refine ⟨k', fd, le, rk.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans (le_trans ?_ (hc (N + 2) (by omega))))),
    mem none, fun c₀ x m hm => ?_⟩
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    beta_reduce
    gcongr <;> omega
  · have b0Impl : ∀ x : ℤ, 0 ≤ x % (2 * N ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
    let x' : idealMvPowerSeries_2 g → Fin (2 * N ^ 2) := fun i => ⟨(x i % (2 * N ^ 2 : ℕ)).toNat,
      (Int.toNat_lt (b0Impl _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩
    have d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ x i - (x' i : ℕ) := fun i => by
      rw [Int.toNat_of_nonneg (b0Impl _)]; exact Int.dvd_self_sub_emod
    clear_value x'
    choose y hy using d
    rw [← (((b1Impl g r).1 T hT).2.2.2 M (none, c₀)).2, finrankIdentityEqAdd b1Impl hT hN, InrInlCondition.addIdentity_11 hM, addIdentity_435 hN M, mul_comm N,
      InrInlCondition.statement_eq_proof_type hT.1 hN (b := inrGtEqMatrix (fun i => ((x' i : ℕ) : ℤ)) + up (-(N : ℤ) • m)) (fun i => ⟨inrGtEqMatrix y i, by
        rw [show x = (fun i => ((x' i : ℕ) : ℤ)) + ((2 * N ^ 2 : ℕ) : ℤ) • y from funext fun i => eq_add_of_sub_eq' (hy i),
          inrGtIdentity, mapSmulElim]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩) (funext fun j => by simp), addIdentity_435 hM N]
    exact mem (some (c₀, x', ⟨m, hm⟩))

end OptimalSubvarieties.ThetaGaloisOrbits.K
