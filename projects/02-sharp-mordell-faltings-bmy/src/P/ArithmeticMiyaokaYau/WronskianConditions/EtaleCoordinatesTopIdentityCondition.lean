import P.ArithmeticMiyaokaYau.WronskianConditions.DimBound

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem expBound_13 (T : BallEtaleSizedIteratesData) (h2 : GenusConditionMatrixCondition) : GenusCondition_2 fun _ Ω _ _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω),
    ∀ η ∈ tailGt X β 2, ∀ a, β (evalEqZero X b (u a) η) ≤ Real.exp (valuationEqOne_2 (logHeightLeFinrank_2 β) b u 1) := by
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb r u η hη a
  obtain ⟨-, p1⟩ := T.val.pole Ω (logHeightLeFinrank_2 β.1) s r b u 1 (fun _ => NNReal.coe_nonneg _) (by simp)
  obtain ⟨Λ, a1, a2⟩ := T.val.onePointZMod_25 Ω F X s b hb β.1 η hη.1
  rw [a2]
  refine NNReal.coe_le_coe.mpr (β.1.map_sum_le (g := ⟨_, (Real.exp_pos _).le⟩) fun π _ => ?_)
  have a3 : β.1 (Λ π) ≤ 1 := by
    exact_mod_cast ((a1 π).trans_eq (h2 L Ω F t₀ hB X β hg s b hb 2 two_pos _ hη.1)).trans
      (NNReal.coe_le_coe.mpr hη.2)
  rw [map_mul]
  refine (mul_le_of_le_one_right' a3).trans (NNReal.coe_le_coe.mp ?_)
  have a4Impl := (p1 _).mp le_rfl 1 le_rfl (fun _ => a) fun _ => π
  rwa [Matrix.det_unique] at a4Impl

def EtaleCoordinatesTopIdentityCondition_2 : Prop := GenusCondition_2 fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω) (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S) (P : Finset S.endInProof) (w : Ω) (θ : ℝ), 0 ≤ θ → IdealMvPolynomialCutMoveData X β M →
  S.GenusRangeBoundCondition → P ⊆ S.topIdentity → (∀ γ ∈ P, S.signIdentity γ ∉ P) → (∀ γ ∈ P, M.SubmoduleSubmoduleConditionCondition β γ w) →
  (∀ a, ∀ η ∈ X.R 2 0, ξ a η = evalEqZero X b (u a) η) → (∀ η ∈ sSupGen_2 X β M P w, ∀ a, β (ξ a η) ≤ Real.exp θ) →
    ModelRangeBoundGenParData X β M P ∧ drop (expLen β (sSupGen_2 X β M P w))
      (expLen β (sSupGen_2 X β M P w) ⊔ fun η => Finset.univ.sup fun a => β (ξ a η)) (X.R 2 0) ≤
        θ + valuationEqOne_2 (logHeightLeFinrank_2 β) b u r - valuationEqOne_2 (logHeightLeFinrank_2 β) b u 1

theorem rangeBoundMemFilter (T : BallEtaleSizedIteratesData) (hL : ValuationValuationSubringIsLocalData) (hc : EtaleCoordinatesTailGtCondition) (hd : EtaleCoordinatesExpCondition) : EtaleCoordinatesTopIdentityCondition_2 := by
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb r u ξ S M P w θ hθ hM hS h1 h2 h3 hξ ho
  have li := hL L Ω F t₀ hB hg X β S M hM hS
  have nd : ∀ γ ∈ P, γ ∈ S.rangeBound := fun γ h => (Finset.mem_filter.mp (h1 h)).1
  have hP : ModelRangeBoundGenParData X β.1 M P := ⟨hM, nd, fun γ => by
    obtain ⟨s, s1, s2⟩ := (li 3).1 le_rfl γ
    exact ⟨s, s1.1, s1.2, s2⟩, fun γ _ => by
    obtain ⟨s, s1, s2⟩ := (li 2).2.1 le_rfl P h1 h2 fun γ' => if γ' = γ then 1 else 0
    exact ⟨s, s1.1, s1.2, s2⟩⟩
  obtain ⟨S', M', P', p1, p2⟩ := hc L Ω F t₀ hB X β S M hM.pre P (fun _ => w) hP
    (fun γ h => ⟨nd γ h, fun h' => ((T.loc.skel L S).2.2.2.2.1 hS γ (nd γ h)).1.mp (h1 h) (h1 h')⟩) h3
  have e : sSupGen_2 X β.1 M P w = sSupGen X β.1 M' P' := Set.ext fun φ => ((p2 φ).trans and_assoc).symm
  rw [e] at ho ⊢
  exact ⟨hP, hd L Ω F t₀ hB X β hg s b hb r u ξ S' M' P' θ hθ p1 hξ ho⟩

theorem familyPole (T : BallEtaleSizedIteratesData) (h2 : GenusConditionMatrixCondition) (hd : EtaleCoordinatesTopIdentityCondition_2) : GenusCondition_5 := by
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb r u ξ hξ ε hε
  obtain ⟨C, rfl⟩ := T.evalEqPow.family L Ω F t₀ hB X
  obtain ⟨S, M, hM, hS, -⟩ := T.evalEqPow.intermediateFieldAlgebraicNumbers L Ω F t₀ hB hg C β
  obtain ⟨hP, h⟩ := hd L Ω F t₀ hB C.X β hg s b hb r u ξ S M ∅ 1 _
    (T.val.pole Ω (logHeightLeFinrank_2 β.1) s r b u 1 (fun _ => NNReal.coe_nonneg _) (by simp)).1 hM hS (by simp) (by simp) (by simp) hξ
    fun η hη a => hξ a η hη.1 ▸ expBound_13 T h2 L Ω F t₀ hB C.X β hg s b hb r u η ⟨hη.1, hη.2.1⟩ a
  refine ⟨S, M, ∅, 1, hP, by simp, ?_⟩
  have g2 : (0 : ℝ) ≤ 2 * genusImpl Ω F - 2 := by
    have : (2 : ℝ) ≤ genusImpl Ω F := by exact_mod_cast hg
    linarith
  rw [add_sub_cancel_left] at h
  simpa using (mul_le_mul_of_nonneg_left h g2).trans (le_add_of_nonneg_right hε.le)

theorem sumEqC (T : BallEtaleSizedIteratesData) {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] {X : Frame k K} {s : ℕ}
    {b : Fin s → k} (hb : AnalyticOnNhdSubfieldCondition X b) {β : Valuation k ℝ≥0} {w n : ℕ} {e : Fin n → K} {δ : ℝ}
    (h : CondSuccCondition (logHeightLeFinrank_2 β) X b w e δ) : ∃ ρ : K →ₗ[k] Fin n → k, ∀ c, ρ (∑ j, c j • e j) = c := by
  have z := (T.val.evalDistinct_2 k K X s b hb (logHeightLeFinrank_2 β) (fun _ => NNReal.coe_nonneg _) (by simp [logHeightLeFinrank_2]) (by simp [logHeightLeFinrank_2]) w 0
    (zero_mem _) 0).2.2
  obtain ⟨ρ, hρ⟩ := (Fintype.linearCombination k e).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.mpr fun c hc => funext fun j => by
      have := (le_ciSup (Finite.bddAbove_range fun j => logHeightLeFinrank_2 β (c j)) j).trans (h.2 c).1
      rw [← Fintype.linearCombination_apply, hc, show matrixInProof_26 (logHeightLeFinrank_2 β) X b w 0 = 0 by simpa [logHeightLeFinrank_2] using z, mul_zero] at this
      exact (map_eq_zero β).mp (NNReal.coe_injective (this.antisymm (NNReal.coe_nonneg _))))
  exact ⟨ρ, fun c => LinearMap.congr_fun hρ c⟩

theorem expIff_2 {x : ℝ≥0} (hx : x ≠ 0) (y : ℝ≥0) (θ : ℝ) : y ≤ Real.exp (θ + logLeNatAbs x) ↔ x * y ≤ Real.exp θ := by
  have c : (0 : ℝ) < x := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)
  rw [Real.exp_add, logLeNatAbs, Real.exp_neg, Real.exp_log c, le_mul_inv_iff₀ c, mul_comm]

theorem dimHm (T : BallEtaleSizedIteratesData) (matrixIdentity_5 : ValuationMatrixCondition_2) (hb : PrimesMatrixCondition_2) (hm : ArithmeticLocCondition) (hs : ElimExpCondition) (hS : Span) (hu : TailGtGenCondition)
    (h2 : GenusConditionMatrixCondition) (h4 : UltrafilterTendstoAtTopRepData) (h5 : AbsoluteValueIsNonarchimedean) (hd : EtaleCoordinatesTopIdentityCondition_2) : OddGenusCondition := by
  intro g
  refine ⟨7, 17, by norm_num, by norm_num, by decide, (2 * g - 2) * (4 * dim g 2 + 5 : ℕ), ?_⟩
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hbrImpl rfl r ν m u ξ G q α δ θ hν hm' a0 a1 hδ hθ hξ hc ht ε hε
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ, χ = 2 * genusImpl Ω F - 2 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 4 * dim (genusImpl Ω F) 2 + 5 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = rankLeMinpoly (logHeightLeFinrank_2 β.1) q := ⟨_, rfl⟩
  have g2 : 0 < χ := by
    have : (2 : ℝ) ≤ genusImpl Ω F := by exact_mod_cast hg
    linarith
  have mid : ∀ x y : ℝ, x < y → ∃ c : Ω, β.1 c ≠ 0 ∧ x < logLeNatAbs (β.1 c) ∧ logLeNatAbs (β.1 c) < y := fun x y h => by
    obtain ⟨c, c0, c1, c2⟩ := FieldPointAbsoluteValueStrictData.continuousLeReal hB β (s := ⟨Real.exp (-y), (Real.exp_pos _).le⟩)
      (s' := ⟨Real.exp (-x), (Real.exp_pos _).le⟩) (Real.exp_lt_exp.mpr (by linarith))
    have c3Impl : (0 : ℝ) < β.1 c := (Real.exp_pos _).trans c1
    exact ⟨c, (map_ne_zero _).mpr c0, lt_neg.mp ((Real.log_lt_iff_lt_exp c3Impl).mpr c2),
      neg_lt.mp ((Real.lt_log_iff_exp_lt c3Impl).mpr c1)⟩
  have lt : ∀ {x y : ℝ≥0}, x ≠ 0 → y ≠ 0 → logLeNatAbs x < logLeNatAbs y → y < x := fun hx hy h =>
    lt_of_not_ge fun h' => h.not_ge ((iffUnfoldNegLeNegIff hy hx).mpr h')
  obtain ⟨η, hη, e1⟩ : ∃ η > 0, ε = χ * (n + 3) * η := ⟨ε / (χ * (n + 3)), by positivity, by field_simp⟩
  obtain ⟨κ, mvPolynomialInProof, k1Impl, k2Impl⟩ := mid δ (δ + η) (by linarith)
  have k3 : β.1 κ ≤ 1 := ((iffUnfoldNegPos mvPolynomialInProof).mp (hδ.trans_lt k1Impl)).le
  have k4 : β.1 κ * Real.exp δ ≤ 1 :=
    ((expIff_2 mvPolynomialInProof ⟨_, (Real.exp_pos δ).le⟩ 0).mp (Real.exp_le_exp.mpr (by linarith))).trans_eq Real.exp_zero
  have sc := fun w (hw : w ∈ ({2, 7, 17, 30, 32} : Finset ℕ)) => h4 L Ω F t₀ hB X β hg s b hbrImpl w _ (G w) δ κ
    (by simp at hw; omega) k4 (hc.isOpenMemTarget w hw)
  obtain ⟨S, M, E, μ, hM, hE, hμ⟩ := hs L Ω F t₀ hB X β hg η hη
  have fromBlocksIdentity := hb L Ω F t₀ hB X β S M hM.pre
  have m0 : β.1 μ ≠ 0 := (map_ne_zero _).mpr hE.small.1
  have m1 := (iffUnfoldNegPos m0).mpr hE.small.2
  have y0Impl : β.1 κ ^ n * β.1 μ ^ 2 ≠ 0 := by simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff', mvPolynomialInProof, m0]; simp
  obtain ⟨y, hy⟩ : ∃ y, y = logLeNatAbs (β.1 κ ^ n * β.1 μ ^ 2) := ⟨_, rfl⟩
  have y1Impl : y = n * logLeNatAbs (β.1 κ) + 2 * logLeNatAbs (β.1 μ) := by
    rw [hy, mulBoundInProof_5 (pow_ne_zero _ mvPolynomialInProof) (pow_ne_zero _ m0), subEqCard_2, subEqCard_2]
    rfl
  have y2 : 0 ≤ y := y1Impl ▸ add_nonneg (mul_nonneg n.cast_nonneg (hδ.trans k1Impl.le)) (by linarith)
  have pl := expBound_13 T h2 L Ω F t₀ hB X β hg s b hbrImpl r u
  have x1 := le_max_left θ (valuationEqOne_2 (logHeightLeFinrank_2 β.1) b u 1 - α * τ)
  have x2Impl := le_max_right θ (valuationEqOne_2 (logHeightLeFinrank_2 β.1) b u 1 - α * τ)
  have powBoundInProof_2 : α * y ≤ y := mul_le_of_le_one_left y2 a1
  obtain ⟨P, w, p1, p2, p3Impl, primrecGtPair⟩ : ∃ (P : Finset S.endInProof) (w : Ω), P ⊆ E ∧ (∀ γ ∈ P, M.SubmoduleSubmoduleConditionCondition β.1 γ w) ∧
      (∀ φ ∈ sSupGen_2 X β.1 M P w, ∀ a, β.1 (ξ a φ) ≤ Real.exp (max θ (valuationEqOne_2 (logHeightLeFinrank_2 β.1) b u 1 - α * τ) + η + y)) ∧
      ∑ γ ∈ P, logLeNatAbs (β.1 w) ^ 2 / M.lengthInProof γ ≤ (α ^ 2 * ∑ i ∈ Finset.range ν, (1 / m i : ℝ)) * τ := by
    rcases le_or_gt (α * (τ - y)) 0 with h | h
    · exact ⟨∅, 1, by simp, by simp, fun φ hφ a => hξ a φ hφ.1 ▸ (pl φ ⟨hφ.1, hφ.2.1⟩ a).trans
        (Real.exp_le_exp.mpr (by linarith)), mul_nonneg (by positivity) (hτ ▸ le_max_left _ _)⟩
    have t1 : 0 < τ - y := (pos_iff_pos_of_mul_pos h).mp (a0.lt_of_ne fun e => by simp [← e] at h)
    have q0 : β.1 q ≠ 0 := (map_ne_zero _).mpr hc.ne
    have t2 : τ = logLeNatAbs (β.1 q) := hτ.trans (max_eq_right_of_lt
      ((lt_max_iff.mp ((show 0 < τ by linarith).trans_eq hτ)).resolve_left (lt_irrefl _)))
    obtain ⟨l, c, g, hl⟩ := hm L Ω F t₀ hB hg X β S M hM hE.primInProof E hE.mulMemOfReal
    have c0 : ∀ γ ∈ E, β.1 (c γ) ≠ 0 := fun γ h => (map_ne_zero _).mpr (hl.size γ h).1
    have c2 : ∀ γ ∈ E, M.lengthInProof γ = logLeNatAbs (β.1 (c γ)) := fun γ h => congrArg logLeNatAbs (hl.size γ h).2.symm
    obtain ⟨ρ, hρ⟩ := sumEqC T hbrImpl (hc.isOpenMemTarget 32 (by simp))
    have hν' : ν ≤ dim (genusImpl Ω F) 32 := hν.trans (Nat.mul_le_mul_right _ (by norm_num))
    have co : ∀ (t : ℕ → ℝ≥0) φ, ArithmeticRelativeFormCarrier (logHeightLeFinrank_2 β.1) (G 32) ν (fun j => Real.exp δ * t j) φ → ∀ i : Fin ν,
        β.1 (κ * ρ φ (i.castLE hν')) ≤ t i := by
      rintro t _ ⟨c, rfl, hc⟩ i
      rw [hρ, map_mul, ← NNReal.coe_le_coe, NNReal.coe_mul]
      exact (mul_le_mul_of_nonneg_left (hc _ i.2) (NNReal.coe_nonneg _)).trans
        (mul_assoc (β.1 κ : ℝ) _ _ ▸ mul_le_of_le_one_left (NNReal.coe_nonneg _) k4)
    have sp := hS L Ω F t₀ hB hg X β S M hM E μ hE
    obtain ⟨σ, σ1, σ2, σ3⟩ := dimBound_13 matrixIdentity_5 hl (fromBlocksIdentity 32).2.2.1 ((fromBlocksIdentity 2).2.2.2 30)
      (fun γ h => (iffUnfoldNegPos (c0 γ h)).mp (c2 γ h ▸ m1.trans (hE.len γ h).2)) G q κ μ m
      (fun i => .proj (i.castLE hν') ∘ₗ ρ) (Fin.castLE hν') hν k3 hE.small.2.le hm'
      (hn ▸ lt y0Impl q0 (by linarith)) sc
      (fun i j => by simpa [Pi.single_apply, eq_comm] using congrFun (hρ (Pi.single j 1)) (i.castLE hν'))
      (Fin.castLE_injective _) (fun i j j' k => co (fun j => β.1 q ^ m j) _ (ht.wr j j' k) i)
      (fun i j k hj => co (fun _ => β.1 q) _ (ht.sq j k hj) i) sp
    obtain ⟨w, finsuppStrictBound, w1Impl, w2Impl⟩ := mid _ _ (max_lt h (sub_lt_self _ hη))
    rw [max_lt_iff] at w1Impl
    have submoduleExpSym := (iffUnfoldNegPos finsuppStrictBound).mp w1Impl.1
    have n1 : ∀ i : Fin ν, (1 : ℝ) ≤ m i := fun i => Nat.one_le_cast.mpr (hm' i)
    have n2Impl : ∀ i : Fin ν, m i * (τ - y) ≤ M.lengthInProof (σ i) := fun i => by
      have := (iffUnfoldNegLeNegIff (pow_ne_zero _ q0) (mul_ne_zero y0Impl (c0 _ (σ2 i).1))).mpr (hn ▸ (σ2 i).2)
      rw [mulBoundInProof_5 y0Impl (c0 _ (σ2 i).1), subEqCard_2, ← t2, ← hy, ← c2 _ (σ2 i).1] at this
      nlinarith [n1 i]
    have sub : Finset.univ.image σ ⊆ E := Finset.image_subset_iff.mpr fun i _ => (σ2 i).1
    refine ⟨_, w, sub, Finset.forall_mem_image.mpr fun i _ => ⟨submoduleExpSym, fun _ => ?_⟩, fun φ hφ a => ?_, ?_⟩
    · refine (hl.size _ (σ2 i).1).2 ▸ lt finsuppStrictBound (c0 _ (σ2 i).1) ?_
      nlinarith [n1 i, n2Impl i, c2 _ (σ2 i).1]
    · choose! e e1 e2 using hφ.2.2
      obtain ⟨f1, f2⟩ := hl.split le_rfl (fromBlocksIdentity 2).2.2.1 sub e (fun γ h => (e1 γ h).trans submoduleExpSym.le) ⟨hφ.1, hφ.2.1⟩
      obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = φ - ∑ γ ∈ Finset.univ.image σ, e γ • g 2 γ := ⟨_, rfl⟩
      rw [← hψ] at f1 f2
      have detBound := ArithmeticLocCondition_2.derivIdealSheafIterate_pow_le k3 (2 * dim (genusImpl Ω F) 2)
      have f3Impl := (fromBlocksIdentity 2).2.2.1 (spanIdentityEq detBound (aMembership_8 f1))
      have s2 := (sc 2 (by simp)).1
      have oneMemPow := hc.op _ (h5 Ω F X β.1 _ ν G q 0 κ (μ ^ 2) _ k3 (ArithmeticLocCondition_2.derivIdealSheafIterate_pow_le hE.small.2.le 2) (by simp) sc
        ((fromBlocksIdentity 2).2.2.2 30) f3Impl fun z hz => by
        obtain ⟨f, u1, primrecGtUnpair, wittVector⟩ := hu L Ω F t₀ hB hg X β S M hM hE.primInProof E hE.mulMemOfReal
          (.range fun j : Fin (dim (genusImpl Ω F) 2) => (if ν ≤ j then κ else 0 * κ) • G 2 j) (by
            rintro _ ⟨j, rfl⟩
            dsimp only
            split_ifs
            exacts [s2 j, mul_smul 0 κ (G 2 j) ▸ (fromBlocksIdentity 2).2.2.1 (spanIdentityEq (by simp) (aMembership_8 (s2 j)))]) _ f3Impl
          (fun γ hγ => by
            have z0 : ∀ a ∈ tailGt X β.1 2, ParTopCondition M γ (a * M.gen X γ ^ 2) ↔ β.1 (l 2 γ a) ≤ β.1 (c γ) := fun a ha => by
              simpa using hl.iff γ hγ 2 a ha 0 (by simp)
            by_cases h : γ ∈ Finset.univ.image σ
            · refine ⟨0, combEqZero, ?_⟩
              rw [sub_zero, z0 _ f3Impl, map_smul, smul_eq_mul, map_mul]
              exact (mul_le_of_le_one_left' detBound).trans ((z0 _ f1).mp (f2 γ hγ (by
                rw [if_pos h]
                exact (hl.iff γ hγ 2 φ ⟨hφ.1, hφ.2.1⟩ _ ((e1 γ h).trans submoduleExpSym.le)).mp (e2 γ h))))
            obtain ⟨j, j1Impl, j2Impl⟩ := σ3 γ hγ (by simpa using h)
            have hValuationSubringGtPowerSeries := (pow_pos (pos_iff_ne_zero.mpr mvPolynomialInProof) _).trans_le j2Impl
            have hPowerSeriesGt : β.1 (κ ^ (2 * dim (genusImpl Ω F) 2) / l 2 γ (κ • G 2 j) * l 2 γ ψ) ≤ 1 :=
              ArithmeticLocCondition_2.finitePlaceLeOne (by rw [map_div₀, map_pow]; exact div_le_one_of_le₀ j2Impl zero_le) (hl.le γ hγ 2 _ f1)
            refine ⟨_, spanIdentityEq hPowerSeriesGt (aMembership_8 (a := κ • G 2 j) ⟨j, by simp [j1Impl]⟩), (z0 _ ?_).mpr ?_⟩
            · rw [sub_eq_add_neg, ← neg_smul]
              exact (fromBlocksIdentity 2).2.2.1 (addIdentity_7 (aMembership_8 f3Impl) (spanIdentityEq (by rwa [β.1.map_neg]) (aMembership_8 (s2 j))))
            · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_right_comm,
                div_mul_cancel₀ _ ((map_ne_zero β.1).mp hValuationSubringGtPowerSeries.ne'), sub_self, map_zero]
              exact zero_le) z hz
        rw [← add_sub_cancel f (_ * z), smul_add]
        exact addIdentity_7 (affinePointSubset (fun _ h => aMembership_8 (.inl h)) (sp f u1 primrecGtUnpair))
          (spanIdentityEq (ArithmeticLocCondition_2.derivIdealSheafIterate_pow_le hE.small.2.le 2) (affinePointSubset (fun _ h => aMembership_8 (.inr h)) wittVector))) a
      rw [← hξ a _ (Submodule.smul_mem _ _ f3Impl.1)] at oneMemPow
      rw [eq_sub_iff_add_eq.mp hψ |>.symm, map_add, map_sum]
      refine NNReal.coe_le_coe.mpr (β.1.map_add_le (g := ⟨_, (Real.exp_pos _).le⟩) (NNReal.coe_le_coe.mp ?_)
        (β.1.map_sum_le fun γ h => NNReal.coe_le_coe.mp ?_))
      · refine hy ▸ (expIff_2 y0Impl _ _).mpr (le_trans ?_ (oneMemPow.trans (Real.exp_le_exp.mpr (by linarith))))
        simp only [map_smul, smul_eq_mul, map_mul, map_pow]
        exact_mod_cast (mul_le_mul_left (mul_le_mul_left (pow_le_pow_right_of_le_one' k3
          (show 4 + 2 * dim (genusImpl Ω F) 2 ≤ n by omega)) _) _).trans_eq (by ring)
      · have d := (hl.dual γ (sub h) 2 le_rfl).1
        rw [map_smul, smul_eq_mul, map_mul, hξ a _ d.1]
        exact (NNReal.coe_le_coe.mpr (mul_le_mul_left (e1 γ h) _)).trans ((expIff_2 finsuppStrictBound _ _).mp
          ((pl _ d a).trans (Real.exp_le_exp.mpr (by linarith [w1Impl.2]))))
    · rw [Finset.sum_image σ1.injOn, Finset.sum_range, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have := n1 i
      refine (div_le_div₀ (by positivity) (pow_le_pow_left₀ w1Impl.1.le w2Impl.le 2) (by positivity) (n2Impl i)).trans
        (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (sub_le_self τ y2) (by positivity)))
      field_simp
  obtain ⟨hP, h⟩ := hd L Ω F t₀ hB X β hg s b hbrImpl r u ξ S M P w _ (by linarith) hM hE.primInProof (p1.trans hE.mulMemOfReal.1)
    (fun γ h h' => (hE.mulMemOfReal.2 γ (hE.mulMemOfReal.1 (p1 h))).mp (p1 h) (p1 h')) p2 hξ p3Impl
  refine ⟨S, M, P, w, hP, p2, ?_⟩
  rw [← hn, ← hχ, e1, ← hτ]
  have hRLeY : y ≤ n * (δ + η) + 2 * η := y1Impl ▸ add_le_add (mul_le_mul_of_nonneg_left k2Impl.le n.cast_nonneg) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h g2.le, mul_le_mul_of_nonneg_left hRLeY g2.le]

end Arithmetic.Parshin.Loc
