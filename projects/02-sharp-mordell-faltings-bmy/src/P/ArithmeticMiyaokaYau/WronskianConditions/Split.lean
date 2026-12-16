import P.ArithmeticMiyaokaYau.WronskianConditions.GenusConditionCondition
import P.ArithmeticMiyaokaYau.WronskianConditions.HballTailGt

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem injectiveBound_6 (matrixIdentity_5 : ValuationMatrixCondition_2) {k ι J : Type} [Field k] [Fintype ι] [Fintype J] (β : Valuation k ℝ≥0)
    (A : ι → J → k) (B : J → ι → k) (κ : k) (hA : ∀ i j, β (A i j) ≤ 1) (hB : ∀ j i, β (B j i) ≤ 1)
    (h : ∀ i i', β (∑ j, A i j * B j i' - if i = i' then κ else 0) < β κ) :
    ∃ σ : ι → J, Function.Injective σ ∧ ∀ i, β κ ^ Fintype.card ι ≤ β (B (σ i) i) := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨isEmptyElim, Function.injective_of_subsingleton _, isEmptyElim⟩
  have k1Impl : 0 < β κ := zero_le.trans_lt (h i₀ i₀)
  have mvPolynomialInProof : κ ≠ 0 := (map_ne_zero _).mp k1Impl.ne'
  have d1 := ArithmeticLocCondition_4.detEqOne_3 β (κ⁻¹ • (Matrix.of A * Matrix.of B)) fun i i' => by
    have : (κ⁻¹ • (Matrix.of A * Matrix.of B)) i i' - (if i = i' then 1 else 0) =
        (∑ j, A i j * B j i' - if i = i' then κ else 0) / κ := by
      split_ifs <;> simp [Matrix.mul_apply, field]
    rw [this, map_div₀, div_lt_one k1Impl]
    exact h i i'
  rw [Matrix.det_smul, map_mul, map_pow, map_inv₀, inv_pow, inv_mul_eq_one₀ (pow_pos k1Impl _).ne'] at d1
  obtain ⟨σ, s1, s2⟩ := matrixIdentity_5 k ι J β (.of A) (.of B) hA ((map_ne_zero β).mp (d1 ▸ (pow_pos k1Impl _).ne'))
  rw [← d1, Matrix.det_apply] at s2
  by_contra hc
  refine s2.not_gt (β.map_sum_lt (pow_pos k1Impl _).ne' fun π _ => ?_)
  obtain ⟨i, hi⟩ := not_forall.mp fun h => hc ⟨σ ∘ π, s1.comp π.injective, h⟩
  have : β (∏ i, B (σ (π i)) i) < β κ ^ Fintype.card ι := by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact (mul_le_of_le_one_right' (Finset.prod_le_one' fun _ _ => hB _ _)).trans_lt (not_le.mp hi)
  rcases Int.units_eq_one_or π.sign with e | e <;> simpa [e] using this

section

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0)
  {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S) (E : Finset S.endInProof)

structure SizeTopParPreData (l : ℕ → S.endInProof → F →ₗ[Ω] Ω) (c : S.endInProof → Ω) (g : ℕ → S.endInProof → F) : Prop where
  size : ∀ β ∈ E, c β ≠ 0 ∧ b (c β) = M.v (S.topInProof β).1 (M.par β)
  le : ∀ β ∈ E, ∀ n, ∀ φ ∈ tailGt X b n, b (l n β φ) ≤ 1
  iff : ∀ β ∈ E, ∀ n, ∀ φ ∈ tailGt X b n, ∀ e, b e ≤ 1 →
    (ParTopCondition M β (φ * M.gen X β ^ n - algebraMap Ω F e) ↔ b (l n β φ - e) ≤ b (c β))
  mul : ∀ β ∈ E, ∀ n n', ∀ φ ∈ tailGt X b n, ∀ ψ ∈ tailGt X b n', b (l (n + n') β (φ * ψ) - l n β φ * l n' β ψ) ≤ b (c β)
  dual : ∀ β ∈ E, ∀ n ≥ 2, g n β ∈ tailGt X b n ∧ ∀ β' ∈ E, b (l n β' (g n β) - if β' = β then 1 else 0) ≤ b (c β')

variable {X b M E} {l : ℕ → S.endInProof → F →ₗ[Ω] Ω} {c : S.endInProof → Ω} {g : ℕ → S.endInProof → F}

omit [Algebra L Ω] in
theorem SizeTopParPreData.split (h : SizeTopParPreData X b M E l c g) {n : ℕ} (hn : 2 ≤ n) (hb : gramEqDet (logHeightLeFinrank_2 b) (tailGt X b n) ⊆ tailGt X b n)
    {P : Finset S.endInProof} (hP : P ⊆ E) (e : S.endInProof → Ω) (he : ∀ β ∈ P, b (e β) ≤ 1) {φ : F} (hφ : φ ∈ tailGt X b n) :
    φ - ∑ β ∈ P, e β • g n β ∈ tailGt X b n ∧ ∀ β' ∈ E, b (l n β' φ - if β' ∈ P then e β' else 0) ≤ b (c β') →
      ParTopCondition M β' ((φ - ∑ β ∈ P, e β • g n β) * M.gen X β' ^ n) := by
  have m : φ - ∑ β ∈ P, e β • g n β ∈ tailGt X b n := hb (by
    rw [sub_eq_add_neg, ← neg_one_smul Ω]
    exact addIdentity_7 (aMembership_8 hφ) (spanIdentityEq (by simp) (sumIdentity_53 _ _ fun β hβ =>
      spanIdentityEq (he β hβ) (aMembership_8 (h.dual β (hP hβ) n hn).1))))
  refine ⟨m, fun β' h' h1 => ?_⟩
  have := (h.iff β' h' n _ m 0 (by simp)).mpr (by
    have : l n β' (φ - ∑ β ∈ P, e β • g n β) - 0 = (l n β' φ - if β' ∈ P then e β' else 0) -
        ∑ β ∈ P, e β * (l n β' (g n β) - if β' = β then 1 else 0) := by
      simp [mul_sub]
    rw [this]
    refine b.map_sub_le h1 (b.map_sum_le fun β hβ => ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_left' (he β hβ)).trans ((h.dual β (hP hβ) n hn).2 β' h'))
  simpa using this

end

def ArithmeticLocCondition : Prop := GenusFrameCondition fun _ _ _ _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ E, SubDegLowFlagData S E → ∃ l c g, SizeTopParPreData X b M E l c g

theorem meanInProof (T : BallEtaleSizedIteratesData) (hb : PrimesMatrixCondition_2) (hI : RangeBoundTopCondition) (hm : CastMatrixCondition) (hx : ValuationSubringMvPolynomial) : ArithmeticLocCondition := by
  intro L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM hS E hE
  have hC := T.evalEqPow.aevalEqAlgebraMap
  have fromBlocksIdentity := hb L Ω F t₀ hB X b S M hM.pre
  have id := hI L Ω F t₀ hB X b S M hM.pre
  have nd : ∀ β ∈ E, β ∈ S.rangeBound := fun β h => (Finset.mem_filter.mp (hE.1 h)).1
  choose! l l1 l2Impl using hm L Ω F t₀ hB X b S M hM.pre
  choose c hc using fun β : S.endInProof => hM.group (S.topInProof β).1 (M.par β)
  choose! g g1 g2 using fun n hn => hx L Ω F t₀ hB hg X b S M hM hS n hn E hE
  have expLeNorm : ∀ β ∈ E, ∀ e, l β (algebraMap Ω F e) = e := fun β h e => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, l1 β (nd β h), smul_eq_mul, mul_one]
  have logLeMul : ∀ β ∈ E, ∀ a ∈ M.idealMvPowerSeries β, b.1 (l β a) ≤ 1 := fun β hβ a h => by
    simpa using b.1.map_add_le (l2Impl β (nd β hβ) a h).1.le (b.algebraMapLeOne_2 (M.ev β a))
  have addBound_3 : ∀ β ∈ E, ∀ a ∈ M.idealMvPowerSeries β, ∀ e, b.1 e ≤ 1 → (ParTopCondition M β (a - algebraMap Ω F e) ↔ b.1 (l β a - e) ≤ b.1 (c β)) :=
    fun β hβ a h e he => by
      rw [(l2Impl β (nd β hβ) _ ((M.ring hC β).sub_mem h (M.algebraMapMembership_3 hC hM.toValuationAlgebraMapInjRedData β he))).2, map_sub, expLeNorm β hβ, hc]
  refine ⟨fun n β => l β ∘ₗ LinearMap.mulRight Ω (M.gen X β ^ n), c, g, fun β _ => ⟨fun h => ?_, (hc β).symm⟩,
    fun β h n φ hφ => logLeMul β h _ (((fromBlocksIdentity n).1 φ).mp hφ β), fun β h n φ hφ => addBound_3 β h _ (((fromBlocksIdentity n).1 φ).mp hφ β),
    fun β h n n' φ hφ ψ hψ => ?_, fun β h n hn => ⟨g1 n hn β h, fun β' h' => ?_⟩⟩
  · have := hc β
    rw [h, map_zero, map_eq_zero] at this
    simpa [this] using (T.loc.coord L Ω F t₀ hB X b S M hM.pre β).2.2.1
  · have m := ((fromBlocksIdentity n).1 φ).mp hφ β
    have m' := ((fromBlocksIdentity n').1 ψ).mp hψ β
    refine (addBound_3 β h _ (((fromBlocksIdentity _).1 _).mp ((fromBlocksIdentity n).2.2.2 n' ⟨φ, hφ, ψ, hψ, rfl⟩) β) _
      (by simpa using mul_le_one' (logLeMul β h _ m) (logLeMul β h _ m'))).mp ?_
    convert (id β).2.2.1 _ _ ((id β).2.2.2.1 _ m _ ((addBound_3 β h _ m' _ (logLeMul β h _ m')).mpr (by simp)))
      ((id β).2.2.2.1 _ (M.algebraMapMembership_3 hC hM.toValuationAlgebraMapInjRedData β (logLeMul β h _ m')) _ ((addBound_3 β h _ m _ (logLeMul β h _ m)).mpr (by simp)))
      using 1
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, map_mul]
    ring
  · refine (addBound_3 β' h' _ (((fromBlocksIdentity n).1 _).mp (g1 n hn β h) β') _ (by split_ifs <;> simp)).mp ?_
    simpa [apply_ite (algebraMap Ω F)] using g2 n hn β h β' h'

end Arithmetic.Parshin.Loc
