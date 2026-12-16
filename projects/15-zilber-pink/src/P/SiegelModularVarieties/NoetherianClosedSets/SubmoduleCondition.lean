import P.MumfordTateHeights.ThetaFunctions.CenterInvariant

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.CcEmodAddMulEdivTheory
open Matrix Complex NumberField OptimalSubvarieties.ThetaGaloisOrbits OptimalSubvarieties.ThetaValueBounds
open ThetaFunctions (subringIdentity detIdentity toSubmoduleInProof finrankIdentity subringInProof_7 intermediateFieldInProof addSubmonoidInProof Std SubringCondition_5 mulMemOfReal IsRat isAlgebraicIff matrixInProof_4 subalgebraEnd_2 MatrixDerivationCondition)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma oneLePow_43 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h : 1 ≤ a) (k : ℕ) : 1 ≤ a ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; simpa using mul_le_mul' ih h

lemma oneBound_294 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) {ζ : ℂ} {n : ℕ} (hn : 0 < n)
    (h : ζ ^ n = 1) : ν ζ ≤ 1 := by
  by_contra hc
  push_neg at hc
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h2 : ν ζ ≤ ν ζ ^ (k + 1) := by
    rw [pow_succ]; simpa using mul_le_mul' (oneLePow_43 hc.le k) (le_refl (ν ζ))
  have h3 : ν ζ ^ (k + 1) = 1 := by rw [← map_pow, h, map_one]
  exact absurd (hc.trans_le (h2.trans h3.le)) (lt_irrefl _)

lemma sumLeCard_35 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) (t : Γ) (ht : MatrixSubmoduleArithmeticAction ν t) {β : Type}
    [DecidableEq β] (s : Finset β) (f : β → ℂ) (B : Γ) (hB : ∀ b ∈ s, ν (f b) ≤ B) :
    ν (∑ b ∈ s, f b) ≤ t ^ s.card * B := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hc : (insert a s).card = s.card + 1 := by simp [ha]
    rw [hc]
    have h3 := ih (fun b hb => hB b (Finset.mem_insert_of_mem hb))
    have h2 : ν (f a) ≤ t ^ s.card * B :=
      (hB a (Finset.mem_insert_self a s)).trans (by simpa using mul_le_mul' (oneLePow_43 ht.1 s.card) (le_refl B))
    calc ν (f a + ∑ b ∈ s, f b) ≤ t * max (ν (f a)) (ν (∑ b ∈ s, f b)) := ht.2 _ _
      _ ≤ t * (t ^ s.card * B) := mul_le_mul' (le_refl t) (max_le h2 h3)
      _ = t ^ (s.card + 1) * B := by rw [pow_succ, mul_assoc]; exact mul_left_comm _ _ _

lemma mulIdentity_970 (k : IntermediateField ℚ ℂ) {κ : Type} (v : κ → ℂ) (h : SubmoduleMatrixCondition k v) :
    ∃ R : ℂ, ∀ i, ∃ c ∈ k, v i = c * R := by
  by_cases h0 : ∃ i0, v i0 ≠ 0
  · obtain ⟨i0, hi0Impl⟩ := h0
    exact ⟨v i0, fun i => ⟨v i / v i0, h i i0, (div_mul_cancel₀ _ hi0Impl).symm⟩⟩
  · push_neg at h0
    exact ⟨0, fun i => ⟨0, zero_mem k, by simp [h0 i]⟩⟩

lemma zeroMemMulDivMulRight (k : IntermediateField ℚ ℂ) {κ : Type} (v : κ → ℂ) (R : ℂ) (h : ∀ i, ∃ c ∈ k, v i = c * R) :
    SubmoduleMatrixCondition k v := by
  intro i j
  obtain ⟨ci, hci, hi⟩ := h i
  obtain ⟨cjImpl, hcj, hj⟩ := h j
  rw [hi, hj]
  by_cases hR : R = 0
  · simp [hR, zero_mem]
  · rw [mul_div_mul_right _ _ hR]; exact div_mem hci hcj

lemma addEqMul_77 (a b : ℝ) : ThetaFunctions.eeImpl (a + b) = ThetaFunctions.eeImpl a * ThetaFunctions.eeImpl b := by
  unfold ThetaFunctions.eeImpl; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma powEqMul_101 (a : ℝ) (n : ℕ) : ThetaFunctions.eeImpl a ^ n = ThetaFunctions.eeImpl (n * a) := by
  unfold ThetaFunctions.eeImpl; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma oneIdentity_285 (z : ℤ) : ThetaFunctions.eeImpl z = 1 := by
  unfold ThetaFunctions.eeImpl
  rw [← Complex.exp_int_mul_two_pi_mul_I z]; congr 1; push_cast; ring

lemma valueNeZero_562 (a : ℝ) : ThetaFunctions.eeImpl a ≠ 0 := Complex.exp_ne_zero _

lemma subringIdentityIdentity_139 (E : Matrix ι ι ℤ) (x x' y : ι → ℝ) : subringIdentity E (x + x') y = subringIdentity E x y + subringIdentity E x' y := by
  unfold ThetaFunctions.subringIdentity; rw [add_dotProduct]

lemma subringIdentityIdentity_240 (E : Matrix ι ι ℤ) (x y y' : ι → ℝ) : subringIdentity E x (y + y') = subringIdentity E x y + subringIdentity E x y' := by
  unfold ThetaFunctions.subringIdentity; rw [mulVec_add, dotProduct_add]

lemma powEqSubring_2 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ) (intermediateFieldInProof_131 : intermediateFieldInProof E J θ) (N : ℕ) (hN : 0 < N)
    (x : ι → ℤ) : ∃ (r : ι → Fin N) (u : ℂ), u ^ (2 * N) = 1 ∧ ∀ P, subringInProof_7 E (finrankIdentity N x) θ P = u * isAlgClosedIsLocalRing E θ N P r := by
  have reflInProof_9 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNpos : (0 : ℤ) < N := by exact_mod_cast hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  let r : ι → Fin N := fun i => ⟨(x i % N).toNat, by
      have h1 := Int.emod_nonneg (x i) reflInProof_9
      have h2 := Int.emod_lt_of_pos (x i) hNpos
      omega⟩
  let t : ι → ℤ := fun i => x i / N
  have hR : ∀ i, (((r i : ℕ)) : ℤ) = x i % N := fun i => Int.toNat_of_nonneg (Int.emod_nonneg _ reflInProof_9)
  have hx : finrankIdentity N x = finrankIdentity N (fun i => ((r i : ℕ) : ℤ)) + toSubmoduleInProof t := by
    funext i
    show (x i : ℝ) / N = ((((r i : ℕ)) : ℤ) : ℝ) / N + ((x i / N : ℤ) : ℝ)
    rw [hR]
    have hxi : (x i : ℝ) = ((x i % N : ℤ) : ℝ) + N * ((x i / N : ℤ) : ℝ) := by
      exact_mod_cast (Int.emod_add_mul_ediv (x i) N).symm
    rw [hxi]
    field_simp
  obtain ⟨ε, hε2, hper⟩ : ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ Q, ThetaFunctions.eeImpl (subringIdentity E (toSubmoduleInProof t) Q / 2) * θ (Q + toSubmoduleInProof t) = ε * θ Q := by
    rcases intermediateFieldInProof_131.mapsToIdentity t with hp | hp
    · exact ⟨1, by norm_num, fun Q => by simpa [ThetaFunctions.subringInProof_7] using congrFun hp Q⟩
    · exact ⟨-1, by norm_num, fun Q => by simpa [ThetaFunctions.subringInProof_7] using congrFun hp Q⟩
  set R : ι → ℤ := fun i => ((r i : ℕ) : ℤ) with hSubmoduleConditionEqMaxSubmodule
  refine ⟨r, ε * ThetaFunctions.eeImpl (-(subringIdentity E (toSubmoduleInProof t) (finrankIdentity N R)) / 2), ?_, ?_⟩
  · obtain ⟨z0, hz0Impl⟩ : ∃ z0 : ℤ, subringIdentity E (toSubmoduleInProof t) (finrankIdentity N R) * N = z0 := by
      refine ⟨t ⬝ᵥ E *ᵥ R, ?_⟩
      simp only [ThetaFunctions.subringIdentity, ThetaFunctions.finrankIdentity, ThetaFunctions.toSubmoduleInProof, dotProduct, mulVec, Matrix.map_apply]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [mul_pow, pow_mul, hε2, one_pow, one_mul, powEqMul_101]
    have : ((2 * N : ℕ) : ℝ) * (-(subringIdentity E (toSubmoduleInProof t) (finrankIdentity N R)) / 2) = ((-z0 : ℤ) : ℝ) := by
      push_cast; rw [← hz0Impl]; ring
    rw [this, oneIdentity_285]
  · intro P
    have hLogEmbeddingIdentity := hper (P + finrankIdentity N R)
    show ThetaFunctions.eeImpl (subringIdentity E (finrankIdentity N x) P / 2) * θ (P + finrankIdentity N x) = _ * (ThetaFunctions.eeImpl (subringIdentity E (finrankIdentity N R) P / 2) * θ (P + finrankIdentity N R))
    rw [hx, ← add_assoc]
    have key : ThetaFunctions.eeImpl (subringIdentity E (finrankIdentity N R + toSubmoduleInProof t) P / 2) =
        ThetaFunctions.eeImpl (subringIdentity E (toSubmoduleInProof t) (P + finrankIdentity N R) / 2) * ThetaFunctions.eeImpl ((subringIdentity E (finrankIdentity N R) P - subringIdentity E (toSubmoduleInProof t) (finrankIdentity N R)) / 2) := by
      rw [← addEqMul_77, subringIdentityIdentity_139, subringIdentityIdentity_240]; congr 1; ring
    have key2Impl : ThetaFunctions.eeImpl (-(subringIdentity E (toSubmoduleInProof t) (finrankIdentity N R)) / 2) * ThetaFunctions.eeImpl (subringIdentity E (finrankIdentity N R) P / 2) =
        ThetaFunctions.eeImpl ((subringIdentity E (finrankIdentity N R) P - subringIdentity E (toSubmoduleInProof t) (finrankIdentity N R)) / 2) := by
      rw [← addEqMul_77]; congr 1; ring
    rw [key, mul_comm (ThetaFunctions.eeImpl (subringIdentity E (toSubmoduleInProof t) (P + finrankIdentity N R) / 2)), mul_assoc, hLogEmbeddingIdentity, ← key2Impl]
    ring

lemma finrankIdentityIdentity_24 (naturalInProof_65 : ℕ) (hValuePos_36 : 0 < naturalInProof_65) (c : ι → Fin 2) :
    finrankIdentity (2 * naturalInProof_65) (fun i => (naturalInProof_65 : ℤ) * ((c i : ℕ) : ℤ)) = mulMemOfReal c := by
  funext i
  have : (naturalInProof_65 : ℝ) ≠ 0 := by exact_mod_cast hValuePos_36.ne'
  simp only [ThetaFunctions.finrankIdentity, ThetaFunctions.mulMemOfReal]
  push_cast
  field_simp

theorem submoduleCondition_27 (expInProof_149 : PolynomialMonicCondition) : SubmoduleCondition_6 := by
  intro ι _ _ E J θ A D M p k intermediateFieldInProof_131 hNZ dualInProof_80 hIso hM0Impl hM2
  obtain ⟨naturalInProof_65, rfl⟩ := hM2
  intro N p'
  have hValuePos_36 : 0 < naturalInProof_65 := by omega
  have hD : 0 < D := hIso.1
  have hN : 0 < N := by positivity
  obtain ⟨s, hs0, hsK⟩ := dualInProof_80 (Fin 2) A D hIso
  obtain ⟨y, hy⟩ : ∃ y : ι × Fin 2 → ℝ, ∀ i, y (i, 0) = 0 ∧ y (i, 1) = p i :=
    ⟨fun q => if q.2 = 1 then p q.1 else 0, fun i => by simp⟩
  have hp' : (fun i => ((D : ℝ)⁻¹ • matrixInProof_4 (isAlgebraicIff A) *ᵥ y) (i, 0)) = p' := by
    funext i
    simp only [p', Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hy, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, ThetaFunctions.matrixInProof_4, ThetaFunctions.isAlgebraicIff, OptimalSubvarieties.matrixInProof_4, matrixInProof_123, Matrix.map_apply, Matrix.of_apply, mul_zero,
      zero_add, Finset.mul_sum]
  obtain ⟨cc, hcc⟩ := hNZ (fun i => ((D : ℝ)⁻¹ • matrixInProof_4 (isAlgebraicIff A) *ᵥ y) (i, 1))
  let c1 : ι → ℤ := fun i => (naturalInProof_65 : ℤ) * ((cc i : ℕ) : ℤ)
  set F := subringInProof_7 E (finrankIdentity (2 * naturalInProof_65) c1) θ (fun i => ((D : ℝ)⁻¹ • matrixInProof_4 (isAlgebraicIff A) *ᵥ y) (i, 1)) with hArgIdentity
  have hF : F ≠ 0 := by
    rw [hArgIdentity, finrankIdentityIdentity_24 naturalInProof_65 hValuePos_36 cc]
    exact mul_ne_zero (valueNeZero_562 _) hcc
  have hsF : s * F ≠ 0 := mul_ne_zero hs0 hF
  obtain ⟨cc', hMaxEqLeMaxLeft⟩ := hNZ p'
  let ccInProof : ι → Fin (2 * naturalInProof_65) := fun i => ⟨naturalInProof_65 * (cc' i : ℕ), by
    have h1 : (cc' i : ℕ) < 2 := (cc' i).2
    have h2 : naturalInProof_65 * (cc' i : ℕ) ≤ naturalInProof_65 * 1 := Nat.mul_le_mul_left _ (by omega)
    omega⟩
  have hcl0 : isAlgClosedIsLocalRing E θ (2 * naturalInProof_65) p' ccInProof ≠ 0 := by
    have : finrankIdentity (2 * naturalInProof_65) (fun i => ((ccInProof i : ℕ) : ℤ)) = mulMemOfReal cc' := by
      rw [← finrankIdentityIdentity_24 naturalInProof_65 hValuePos_36 cc']
      funext i
      simp [ccInProof]
    show subringInProof_7 E (finrankIdentity (2 * naturalInProof_65) (fun i => ((ccInProof i : ℕ) : ℤ))) θ p' ≠ 0
    rw [this]
    exact mul_ne_zero (valueNeZero_562 _) hMaxEqLeMaxLeft
  obtain ⟨caImpl, hca⟩ : ∃ f : (ι → Fin (2 * naturalInProof_65)) → ι × Fin 2 → ℤ, ∀ a i, f a (i, 0) = ((a i : ℕ) : ℤ) ∧ f a (i, 1) = c1 i :=
    ⟨fun a q => if q.2 = 1 then c1 q.1 else ((a q.1 : ℕ) : ℤ), fun a i => by simp⟩
  choose ζ X hζ hX using fun a => hsK (2 * naturalInProof_65) hM0Impl (caImpl a)
  have hEqImpl : ∀ a, s * (isAlgClosedIsLocalRing E θ (2 * naturalInProof_65) p' a * F) = ∑ m, ζ a m *
      (subringInProof_7 E (finrankIdentity N (fun i => X a m (i, 0))) θ 0 * subringInProof_7 E (finrankIdentity N (fun i => X a m (i, 1))) θ p) := by
    intro a
    have h := hX a y
    simp only [Fin.prod_univ_two] at h
    have e0 : (fun i => caImpl a (i, 0)) = fun i => ((a i : ℕ) : ℤ) := funext fun i => (hca a i).1
    have e1 : (fun i => caImpl a (i, 1)) = c1 := funext fun i => (hca a i).2
    have y0Impl : (fun i => y (i, 0)) = 0 := funext fun i => (hy i).1
    have y1Impl : (fun i => y (i, 1)) = p := funext fun i => (hy i).2
    rw [e0, e1, hp'] at h
    simp only [y0Impl, y1Impl] at h
    exact h
  let w : (ι → Fin N) × (ι → Fin N) → ℂ := fun q => isAlgClosedIsLocalRing E θ N p q.1 * isAlgClosedIsLocalRing E θ N 0 q.2
  have htermImpl : ∀ a m, ∃ (ρ : ℂ) (q : (ι → Fin N) × (ι → Fin N)), ρ ^ (2 * N ^ 2) = 1 ∧
      ζ a m * (subringInProof_7 E (finrankIdentity N (fun i => X a m (i, 0))) θ 0 * subringInProof_7 E (finrankIdentity N (fun i => X a m (i, 1))) θ p) = ρ * w q := by
    intro a m
    obtain ⟨tendstoGtAtTop, u0, hu0, h0⟩ := powEqSubring_2 E J θ intermediateFieldInProof_131 N hN (fun i => X a m (i, 0))
    obtain ⟨r1, u1, hu1, h1⟩ := powEqSubring_2 E J θ intermediateFieldInProof_131 N hN (fun i => X a m (i, 1))
    have hz : ζ a m ^ (2 * N ^ 2) = 1 := hζ a m
    have sq : ∀ u : ℂ, u ^ (2 * N) = 1 → u ^ (2 * N ^ 2) = 1 := by
      intro u hu; rw [show 2 * N ^ 2 = 2 * N * N by ring, pow_mul, hu, one_pow]
    refine ⟨ζ a m * u0 * u1, (r1, tendstoGtAtTop), ?_, ?_⟩
    · rw [mul_pow, mul_pow, hz, sq u0 hu0, sq u1 hu1]; simp
    · rw [h0, h1]; simp only [w]; ring
  choose ρ q hρ hq using htermImpl
  have hxsum : ∀ a, ((s * F) • isAlgClosedIsLocalRing E θ (2 * naturalInProof_65) p') a = ∑ m, ρ a m * w (q a m) := by
    intro a
    rw [Pi.smul_apply, smul_eq_mul, show s * F * isAlgClosedIsLocalRing E θ (2 * naturalInProof_65) p' a = s * (isAlgClosedIsLocalRing E θ (2 * naturalInProof_65) p' a * F) by ring,
      hEqImpl a]
    exact Finset.sum_congr rfl fun m _ => hq a m
  have hcard : Fintype.card (ι × Fin 2 → Fin (2 * D)) = (2 * D) ^ (2 * Fintype.card ι) := by
    simp [Fintype.card_fun, Fintype.card_prod, mul_comm]
  have hLe : Le ((2 * D) ^ (2 * Fintype.card ι)) ((s * F) • isAlgClosedIsLocalRing E θ (2 * naturalInProof_65) p') w := by
    intro Γ _ ν t ht
    apply Finset.sup_le
    intro a _
    rw [hxsum a, ← hcard, ← Finset.card_univ]
    refine sumLeCard_35 ν t ht _ _ _ fun m _ => ?_
    rw [map_mul]
    calc ν (ρ a m) * ν (w (q a m)) ≤ 1 * dNotMemAdjoin ν w :=
          mul_le_mul' (oneBound_294 ν (by positivity) (hρ a m))
            (Finset.le_sup (f := fun i => ν (w i)) (Finset.mem_univ (q a m)))
      _ = dNotMemAdjoin ν w := one_mul _
  constructor
  · intro hLamMembership hA0Impl
    obtain ⟨hMem_22, hAevalEqPow⟩ := expInProof_149.2.2 _ _ (isAlgClosedIsLocalRing E θ N p) (isAlgClosedIsLocalRing E θ N 0) hLamMembership hA0Impl
    have hx0 : (s * F) • isAlgClosedIsLocalRing E θ (2 * naturalInProof_65) p' ≠ 0 := by
      intro h
      have := congrFun h ccInProof
      rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      exact mul_ne_zero hsF hcl0 this
    obtain ⟨hAx, hpx⟩ := (expInProof_149.1 _ _ ((s * F) • isAlgClosedIsLocalRing E θ (2 * naturalInProof_65) p') w _ hLe).2 hMem_22 hx0
    obtain ⟨hAlgebraMapIdentity_74, hEvalEqInvInv⟩ := (expInProof_149.2.1 _ _ hAx).1 (s * F)⁻¹ (inv_ne_zero hsF)
    rw [inv_smul_smul₀ hsF] at hAlgebraMapIdentity_74 hEvalEqInvInv
    refine ⟨hAlgebraMapIdentity_74, ?_⟩
    rw [hEvalEqInvInv]
    have hValuationEqBy_12 : sInfAlg w = sInfAlg (isAlgClosedIsLocalRing E θ N p) + sInfAlg (isAlgClosedIsLocalRing E θ N 0) := hAevalEqPow
    rw [hValuationEqBy_12] at hpx
    push_cast at hpx ⊢
    linarith
  · intro hex arithmeticCondition_166 hR0Impl
    have hprim : IsPrimitiveRoot (SiegelModularVarieties.ex (1 / ((2 * N ^ 2 : ℕ) : ℂ))) (2 * N ^ 2) := by
      have := Complex.isPrimitiveRoot_exp (2 * N ^ 2) (by positivity)
      convert this using 1
      unfold SiegelModularVarieties.ex
      congr 1
      ring
    haveI : NeZero (2 * N ^ 2) := ⟨by positivity⟩
    have hAlgebraMapMembership_2 : ∀ a m, ρ a m ∈ k := by
      intro a m
      obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one (hρ a m)
      rw [← hi]
      exact pow_mem hex i
    obtain ⟨R1Impl, hR1⟩ := mulIdentity_970 k _ arithmeticCondition_166
    obtain ⟨intermediateFieldFrame, hValueNonneg_79⟩ := mulIdentity_970 k _ hR0Impl
    choose realInProof_50 hOneStrictBound_3 ccInProof_3 using hR1
    choose padicAlgCl_21 hValueNonneg_22 ccInProof_2 using hValueNonneg_79
    have castAddInProof_7 : SubmoduleMatrixCondition k ((s * F) • isAlgClosedIsLocalRing E θ (2 * naturalInProof_65) p') := by
      apply zeroMemMulDivMulRight k _ (R1Impl * intermediateFieldFrame)
      intro a
      refine ⟨∑ m, ρ a m * (realInProof_50 (q a m).1 * padicAlgCl_21 (q a m).2), ?_, ?_⟩
      · exact sum_mem fun m _ => mul_mem (hAlgebraMapMembership_2 a m) (mul_mem (hOneStrictBound_3 _) (hValueNonneg_22 _))
      · rw [hxsum a, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [w]
        rw [ccInProof_3, ccInProof_2]
        ring
    intro a a'
    have := castAddInProof_7 a a'
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hsF] at this
    exact this

end OptimalSubvarieties.CcEmodAddMulEdivTheory
