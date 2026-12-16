module
public import P.EffectiveVojtaInequality.SumProductEstimates.BGtPrimePrimeSetoidData
public import P.EffectiveVojtaInequality.SumProductEstimates.SuppImageBound
public import P.EffectiveVojtaInequality.SumProductEstimates.AddLeMul
public import P.EffectiveVojtaInequality.SumProductEstimates.EvalIff
public import P.EffectiveVojtaInequality.SumProductEstimates.SuppIdentityRefin

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Real SuppLamTheory ConcaveOnIdConcaveOnTheory LeMapSumFilterFilterTheory MaxSubMinEqAbsLeMapSumTheory
open scoped Classical

theorem powStrictBound_121 (ε θ : ℝ) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) (hθ : 0 < θ) (hIsNonarchimedeanBound : θ ≤ 1 / 2) :
    0 < (ε * θ / 24) ^ 2 / 2 ∧ (ε * θ / 24) ^ 2 / 2 ≤ 1 ∧
    ∀ {Ω₁ Ω₂ α β γ : Type} (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
      (W : Ω₁ × Ω₂ → γ), LamCondition_10 ε μ₁ μ₂ X lam Y mu W → ∀ r : ℕ, 1 ≤ r → θ < arithmeticOrder_4 μ₁ μ₂ X Y (r - 1 : ℕ) →
      (ε * θ / 24) ^ 2 / 2 ≤ ((μ₁.inlMemInr μ₂).mvPolynomialIffAeval_2 W).arithmeticOrder (fun p =>
          (⌈(ε * θ / 24) ^ 2 / 2 * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
  set t := ε * θ / 24 with ht
  have ht0Impl : 0 < t := by positivity
  have ht1Impl : t ≤ 1 := by rw [ht]; nlinarith
  refine ⟨by positivity, by nlinarith, ?_⟩
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W H r hr hToNNRealEqNNReal
  obtain ⟨h₁, h₂, hm₁, hm₂, hW, hn₁, hn₂⟩ := H
  set ν := μ₁.inlMemInr μ₂ with logFinrankOrder
  have hν : ν.SuppCondition := by
    refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
    show ∑ ω ∈ μ₁.supp ×ˢ μ₂.supp, μ₁.w ω.1 * μ₂.w ω.2 = 1
    rw [Finset.sum_product, ← Finset.sum_mul_sum, h₁.2, h₂.2, one_mul]
  set c := ε * θ / 8 with submoduleInProof_696
  have hOneStrictBound_3 : 2 * (t ^ 2 / 2) ≤ 1 := by nlinarith
  have hPowBound_83 : logInProof_22 (2 * (t ^ 2 / 2)) ≤ c := by
    rw [show 2 * (t ^ 2 / 2) = t ^ 2 by ring]
    have := logLeMul_22 ht0Impl.le ht1Impl
    rw [submoduleInProof_696]; rw [ht] at this; linarith
  have hrrImpl : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub hr]; simp
  have hsupp : ∀ p ∈ (ν.mvPolynomialIffAeval_2 W).supp, X p.1.1 + Y p.1.2 = X p.2.1 + Y p.2.2 := by
    intro p hp
    simp only [matrixInProof_18.mvPolynomialIffAeval_2, Finset.mem_filter, Finset.mem_product] at hp
    have := hW p.1 hp.1.1 p.2 hp.1.2 hp.2
    simp only [Prod.mk.injEq] at this
    exact this.2.2
  have algebraMapInProof_149 := valueNonneg_72 ν hν W
  have hCardEqMinIndexCard : μ₁.arithmeticOrder (fun ω => ((r - 1 : ℕ) : ℝ) < |(X ω : ℝ)|) ≤
      μ₁.arithmeticOrder (fun ω => (r : ℝ) - 1 / 2 < ((1 * X ω : ℤ) : ℝ)) +
        μ₁.arithmeticOrder (fun ω => (r : ℝ) - 1 / 2 < ((-1 * X ω : ℤ) : ℝ)) := by
    refine addBound_91 μ₁ h₁.1 fun ω _ h => ?_
    rw [hrrImpl] at h
    have hr' : (r : ℤ) - 1 < |X ω| := by exact_mod_cast h
    push_cast
    rcases le_or_gt 0 (X ω) with hx | hx
    · left; rw [abs_of_nonneg hx] at hr'; have : (r : ℝ) ≤ X ω := by exact_mod_cast (by omega : (r : ℤ) ≤ X ω)
      linarith
    · right; rw [abs_of_neg hx] at hr'; have : (r : ℝ) ≤ -X ω := by exact_mod_cast (by omega : (r : ℤ) ≤ -X ω)
      linarith
  have hArithmeticOrderBound : μ₂.arithmeticOrder (fun ω => ((r - 1 : ℕ) : ℝ) < |(Y ω : ℝ)|) ≤
      μ₂.arithmeticOrder (fun ω => (r : ℝ) - 1 / 2 < ((1 * Y ω : ℤ) : ℝ)) +
        μ₂.arithmeticOrder (fun ω => (r : ℝ) - 1 / 2 < ((-1 * Y ω : ℤ) : ℝ)) := by
    refine addBound_91 μ₂ h₂.1 fun ω _ h => ?_
    rw [hrrImpl] at h
    have hr' : (r : ℤ) - 1 < |Y ω| := by exact_mod_cast h
    push_cast
    rcases le_or_gt 0 (Y ω) with hx | hx
    · left; rw [abs_of_nonneg hx] at hr'; have : (r : ℝ) ≤ Y ω := by exact_mod_cast (by omega : (r : ℤ) ≤ Y ω)
      linarith
    · right; rw [abs_of_neg hx] at hr'; have : (r : ℝ) ≤ -Y ω := by exact_mod_cast (by omega : (r : ℤ) ≤ -Y ω)
      linarith
  have side : ∀ {Ω' δ : Type} (μ : matrixInProof_18 Ω') (hμ : μ.SuppCondition) (Z : Ω' → ℤ) (cl : Ω' → δ) (D : Ω₁ × Ω₂ → ℤ),
      (∀ l, 2 * μ.arithmeticOrder (fun ω => cl ω = l ∧ 0 < Z ω) ≤ μ.arithmeticOrder fun ω => cl ω = l) →
      (∀ ρ : ℝ, 0 < ρ → μ.suppInProof (fun ω => ρ < (Z ω : ℝ)) cl = 0 ∨
        ε * μ.suppInProof (fun ω => ρ < (Z ω : ℝ)) cl < ν.suppInProof (fun ω => ρ < (D ω : ℝ)) W) →
      θ / 4 < μ.arithmeticOrder (fun ω => (r : ℝ) - 1 / 2 < (Z ω : ℝ)) →
      t ^ 2 / 2 ≤ (ν.mvPolynomialIffAeval_2 W).arithmeticOrder (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) := by
    intro Ω' δ μ hμ Z cl D hLamIdentity_15 hnc hbig
    refine mulBoundInProof_216 ν hν W D r hr (t ^ 2 / 2) c (by positivity) hOneStrictBound_3 hPowBound_83 fun j hj => ?_
    have hρ : (0 : ℝ) < j + 1 / 2 := by positivity
    have hJNeR : (j : ℝ) + 1 / 2 ≤ r - 1 / 2 := by
      have : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
      linarith
    have hP := lamBound_49 μ hμ Z cl hLamIdentity_15 _ hρ
    have hmono := unfoldMatrixLe μ hμ.1 (E := fun ω => (r : ℝ) - 1 / 2 < (Z ω : ℝ))
      (F := fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) (fun ω _ h => lt_of_le_of_lt hJNeR h)
    have hH : θ / 8 < μ.suppInProof (fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) cl := by linarith
    rcases hnc _ hρ with h0 | hlt
    · linarith
    · have : c < ε * μ.suppInProof (fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) cl := by
        rw [submoduleInProof_696]; nlinarith
      linarith
  have hSupp : ∀ (D : Ω₁ × Ω₂ → ℤ),
      (∀ p ∈ (ν.mvPolynomialIffAeval_2 W).supp, |D p.1 - D p.2| = |Y p.1.2 - Y p.2.2|) →
      t ^ 2 / 2 ≤ (ν.mvPolynomialIffAeval_2 W).arithmeticOrder (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) →
      t ^ 2 / 2 ≤ (ν.mvPolynomialIffAeval_2 W).arithmeticOrder (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
    intro D hD h
    exact h.trans (unfoldMatrixLe _ algebraMapInProof_149 fun p hp hle => (hD p hp) ▸ hle)
  have hSupp_3 : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ p ∈ (ν.mvPolynomialIffAeval_2 W).supp,
      |s * X p.1.1 - s * X p.2.1| = |Y p.1.2 - Y p.2.2| := by
    intro s hs p hp
    have := hsupp p hp
    rw [← mul_sub, abs_mul, show X p.1.1 - X p.2.1 = Y p.2.2 - Y p.1.2 by linarith, abs_sub_comm]
    rcases hs with rfl | rfl <;> simp
  have hSupp_2 : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ p ∈ (ν.mvPolynomialIffAeval_2 W).supp,
      |s * Y p.1.2 - s * Y p.2.2| = |Y p.1.2 - Y p.2.2| := by
    intro s hs p _
    rw [← mul_sub, abs_mul]
    rcases hs with rfl | rfl <;> simp
  have hSIdentity_3 : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ l, 2 * μ₁.arithmeticOrder (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.arithmeticOrder fun ω => lam ω = l :=
    fun s hs l => hm₁ l s hs
  have hSIdentity_4 : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ l, 2 * μ₂.arithmeticOrder (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.arithmeticOrder fun ω => mu ω = l :=
    fun s hs l => hm₂ l s hs
  have cardBaseChange : θ / 4 < μ₁.arithmeticOrder (fun ω => (r : ℝ) - 1 / 2 < ((1 * X ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₁.arithmeticOrder (fun ω => (r : ℝ) - 1 / 2 < ((-1 * X ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₂.arithmeticOrder (fun ω => (r : ℝ) - 1 / 2 < ((1 * Y ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₂.arithmeticOrder (fun ω => (r : ℝ) - 1 / 2 < ((-1 * Y ω : ℤ) : ℝ)) := by
    unfold arithmeticOrder_4 at hToNNRealEqNNReal
    by_contra hno
    push Not at hno
    linarith [hno.1, hno.2.1, hno.2.2.1, hno.2.2.2]
  rcases cardBaseChange with h | h | h | h
  · exact hSupp (fun ω => 1 * X ω.1) (hSupp_3 1 (Or.inl rfl))
      (side μ₁ h₁ (fun ω => 1 * X ω) lam (fun ω => 1 * X ω.1) (hSIdentity_3 1 (Or.inl rfl))
        (fun ρ hρ => hn₁ 1 ρ (Or.inl rfl) hρ) h)
  · exact hSupp (fun ω => -1 * X ω.1) (hSupp_3 (-1) (Or.inr rfl))
      (side μ₁ h₁ (fun ω => -1 * X ω) lam (fun ω => -1 * X ω.1) (hSIdentity_3 (-1) (Or.inr rfl))
        (fun ρ hρ => hn₁ (-1) ρ (Or.inr rfl) hρ) h)
  · exact hSupp (fun ω => 1 * Y ω.2) (hSupp_2 1 (Or.inl rfl))
      (side μ₂ h₂ (fun ω => 1 * Y ω) mu (fun ω => 1 * Y ω.2) (hSIdentity_4 1 (Or.inl rfl))
        (fun ρ hρ => hn₂ 1 ρ (Or.inl rfl) hρ) h)
  · exact hSupp (fun ω => -1 * Y ω.2) (hSupp_2 (-1) (Or.inr rfl))
      (side μ₂ h₂ (fun ω => -1 * Y ω) mu (fun ω => -1 * Y ω.2) (hSIdentity_4 (-1) (Or.inr rfl))
        (fun ρ hρ => hn₂ (-1) ρ (Or.inr rfl) hρ) h)


theorem decayBGt (bGt : MatrixLogCondition) (ε : ℝ) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) (θ : ℝ) (hθ : 0 < θ)
    (hLe_81 : θ ≤ 1 / 4) (hW : LogCondition_12 ε θ) :
    MatrixLamCondition_2 ε ((ε * θ / 24) ^ 2 / 2) (52 / (θ * ((ε * θ / 24) ^ 2 / 2))) := by
  have decay := @suppImageBound bGt ε hε θ hθ hLe_81 hW
  obtain ⟨hκ, hOneStrictBound_3, sc⟩ := powStrictBound_121 ε θ hε hSubMemPow hθ (by linarith)
  set κ₁ := (ε * θ / 24) ^ 2 / 2 with hκ₁
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W h₁ h₂ hm₁ hm₂ hW hn₁ hn₂
  have H : LamCondition_10 ε μ₁ μ₂ X lam Y mu W := ⟨h₁, h₂, hm₁, hm₂, hW, hn₁, hn₂⟩
  obtain ⟨d0, inrGt⟩ := decay μ₁ μ₂ X lam Y mu W H
  have ex : ∃ r : ℕ, arithmeticOrder_4 μ₁ μ₂ X Y r ≤ θ := by
    obtain ⟨T, hT⟩ := MulLogNonposHttTheory.valueEqZero_494 μ₁ μ₂ X Y
    exact ⟨T, hT ▸ hθ.le⟩
  by_cases hr : Nat.find ex = 0
  · left
    apply d0
    have := Nat.find_spec ex
    rwa [hr, Nat.cast_zero] at this
  · right
    set r := Nat.find ex with aevalCoeff_6
    have r1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast r1
    have hlt : θ < arithmeticOrder_4 μ₁ μ₂ X Y ((r - 1 : ℕ) : ℝ) :=
      lt_of_not_ge (Nat.find_min ex (by omega))
    have hs := sc μ₁ μ₂ X lam Y mu W H r r1 hlt
    set R₁ := ⌈(r : ℝ) / θ⌉₊ with hR₁
    have hOneLeIffNeZeroIdentity_4 : 1 ≤ R₁ := Nat.one_le_iff_ne_zero.mpr (by
      rw [hR₁]; exact (Nat.ceil_pos.mpr (by positivity)).ne')
    have hE := MulLogNonposHttTheory.addLeMul_26 μ₁ μ₂ X lam Y mu h₁ h₂ R₁ hOneLeIffNeZeroIdentity_4 (fun R hR => by
      apply inrGt r R r1 (Nat.find_spec ex)
      have h1 : (r : ℝ) / θ ≤ R := (Nat.le_ceil _).trans (by exact_mod_cast hR)
      rw [div_le_iff₀ hθ] at h1
      linarith)
    refine ⟨⌈κ₁ * r⌉₊, Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne', hs, ?_⟩
    have hc1 : (R₁ : ℝ) ≤ r / θ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hBoundIdentity : 1 ≤ (r : ℝ) / θ := by rw [le_div_iff₀ hθ]; linarith
    have hΔ : κ₁ * r ≤ (⌈κ₁ * r⌉₊ : ℝ) := Nat.le_ceil _
    have key : 26 * (R₁ : ℝ) ≤ 52 / (θ * κ₁) * ⌈κ₁ * r⌉₊ := by
      have : 52 / (θ * κ₁) * (κ₁ * r) = 52 * (r / θ) := by field_simp
      have h3 : 52 / (θ * κ₁) * (κ₁ * r) ≤ 52 / (θ * κ₁) * ⌈κ₁ * r⌉₊ :=
        mul_le_mul_of_nonneg_left hΔ (by positivity)
      linarith
    linarith


theorem MatrixLamCondition_2.mono {ε κ₁ K₁ keyInProof_6 K₁' : ℝ} (h : MatrixLamCondition_2 ε κ₁ K₁) (hκ : keyInProof_6 ≤ κ₁) (hK : K₁ ≤ K₁') :
    MatrixLamCondition_2 ε keyInProof_6 K₁' := by
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W h₁ h₂ hm₁ hm₂ hW hn₁ hn₂
  rcases h μ₁ μ₂ X lam Y mu W h₁ h₂ hm₁ hm₂ hW hn₁ hn₂ with h0 | ⟨Δ, hΔ, hp, hE⟩
  · exact Or.inl h0
  · refine Or.inr ⟨Δ, hΔ, hκ.trans hp, hE.trans ?_⟩
    have : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
    nlinarith

theorem topSmoothHypersurfaces : UnivFilterCondition := by
  intro s ε hSubMemPow hPowStrictBound_2
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hε0 : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hs1 : (1 : ℝ) ≤ s := by nlinarith
  have hExp : 1 ≤ s := by exact_mod_cast hs1
  have hinv : 1 / (s : ℝ) ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 ^ (5000 * s ^ 2) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 ^ (1000 * s ^ 2) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact one_le_pow₀ (by norm_num)
  have hAddBound_21 : 2 ^ 16 * s ^ 2 ≤ 2 ^ (1000 * s ^ 2) := by
    have hs2Impl : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ hExp
    calc 2 ^ 16 * s ^ 2 ≤ 2 ^ 16 * 2 ^ (s ^ 2) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2 ^ (16 + s ^ 2) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (1000 * s ^ 2) := Nat.pow_le_pow_right (by norm_num) (by linarith)
  have hPowIdentity_206 : (2 : ℝ) ^ 16 * (s : ℝ) ^ 2 ≤ E := by rw [hE]; exact_mod_cast hAddBound_21
  have hbig : (2 : ℝ) ^ (16000 * s ^ 2) = M ^ 3 * E := by
    rw [hM, hE, ← pow_mul, ← pow_add]; congr 1; ring
  have hLe_81 : 1 / M ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ M := by
      rw [hM]
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (5000 * s ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
    exact one_div_le_one_div_of_le (by norm_num) h4
  have hValuePos_26 : 0 < 1 / M := by positivity
  have hW : LogCondition_12 ε (1 / M) := by
    have h := (minPosInProof ε hε0 hSubMemPow).2.2
    refine h.mono ?_
    rw [hM]
    exact powLeMin_5 s ε hSubMemPow hPowStrictBound_2
  have hB : MatrixLamCondition_2 ε ((ε * (1 / M) / 24) ^ 2 / 2) (52 / (1 / M * ((ε * (1 / M) / 24) ^ 2 / 2))) :=
    decayBGt suppIdentityRefin ε hε0 hSubMemPow (1 / M) hValuePos_26 hLe_81 hW
  have hκ : 1 / (1152 * (s : ℝ) ^ 2 * M ^ 2) ≤ (ε * (1 / M) / 24) ^ 2 / 2 := by
    have e1 : ε * (1 / M) / 24 = ε / (24 * M) := by field_simp
    have e2 : (1 : ℝ) / (1152 * (s : ℝ) ^ 2 * M ^ 2) = (1 / (s : ℝ) / (24 * M)) ^ 2 / 2 := by
      field_simp; ring
    rw [e1, e2]
    gcongr
  have coeApply : 1152 * (s : ℝ) ^ 2 * M ^ 2 ≤ M ^ 3 * E := by
    have h1 : 1152 * (s : ℝ) ^ 2 ≤ M * E := by nlinarith
    calc 1152 * (s : ℝ) ^ 2 * M ^ 2 = (1152 * (s : ℝ) ^ 2) * M ^ 2 := by ring
      _ ≤ (M * E) * M ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = M ^ 3 * E := by ring
  have h1 : 1 / (2 : ℝ) ^ (16000 * s ^ 2) ≤ (ε * (1 / M) / 24) ^ 2 / 2 := by
    rw [hbig]
    exact (one_div_le_one_div_of_le (by positivity) coeApply).trans hκ
  have h2 : 52 / (1 / M * ((ε * (1 / M) / 24) ^ 2 / 2)) ≤ (2 : ℝ) ^ (16000 * s ^ 2) := by
    rw [hbig]
    have hpos : 0 < 1 / M * (1 / (1152 * (s : ℝ) ^ 2 * M ^ 2)) := by positivity
    calc 52 / (1 / M * ((ε * (1 / M) / 24) ^ 2 / 2)) ≤ 52 / (1 / M * (1 / (1152 * (s : ℝ) ^ 2 * M ^ 2))) :=
          div_le_div_of_nonneg_left (by norm_num) hpos (mul_le_mul_of_nonneg_left hκ (by positivity))
      _ = 59904 * (s : ℝ) ^ 2 * M ^ 3 := by field_simp; ring
      _ ≤ M ^ 3 * E := by nlinarith [pow_pos (lt_of_lt_of_le one_pos hM1) 3]
  exact @MatrixLamCondition_2.mono ε _ _ _ _ hB h1 h2

end Corollaries.SumProduct.ExplicitConstantsForm
