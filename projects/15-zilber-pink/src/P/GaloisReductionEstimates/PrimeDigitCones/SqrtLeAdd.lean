module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.GaloisReductionEstimates.PrimeDigitCones.Submodule

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ZeroFreeHalfPlane.MeasureRealUnionCardBijTheory

theorem sqrtLeAdd_2 {q b k q₀ q' : ℕ} [NeZero q] [NeZero q₀] [NeZero q'] (hb : 2 ≤ b) (hbq : b ^ 4 ≤ q)
    (hq₀ : q₀ = Nat.sqrt q * b) (hq' : q' = q / Nat.sqrt q) {L : MixedSampleSpace → ZMod q} (hL : IsUniformLocal L) :
    ∃ (X : MixedSampleSpace → ZMod q₀) (Y : MixedSampleSpace → ZMod q'), IsUniformLocal (pairVariables X Y) ∧
      ∀ (m : ℕ) [NeZero m], m ≤ b → ∃ E E₀ : MixedSampleSpace → ZMod m,
        IsUniformLocal (pairVariables E E₀) ∧ Indep E₀ (pairVariables (lieLeNorm L) E) ∧
        eventProbability (fun ω => E ω ≠ submoduleInProof_2 m (lieLeNorm L) ω) ≤ (m : ℝ) / q ∧
        eventProbability (fun ω => E₀ ω ≠ submoduleInProof_2 m (lieLeNorm Y) ω) ≤ 3 * (m : ℝ) / b ∧
        ∀ v : ℕ, v ≤ k → eventProbability (fun ω => E ω - ((Nat.sqrt q + v : ℕ) : ZMod m) * E₀ ω ≠
          submoduleInProof_2 m (lieLeNorm (mvPolynomialPolynomial_2 X fun ω' => -(v : ℤ) * lieLeNorm Y ω')) ω) ≤ (6 * (m : ℝ) + 2 * k) / b := by
  classical
  set Q := Nat.sqrt q with hQEqAdd
  have realInProof_35 : b ^ 2 * b ^ 2 ≤ q := by
    calc b ^ 2 * b ^ 2 = b ^ 4 := by ring
      _ ≤ q := hbq
  have hPowEqLeSqrt : b ^ 2 ≤ Q := Nat.le_sqrt.2 realInProof_35
  have hbbImpl : b ≤ b ^ 2 := by nlinarith
  have hBMemRoots : b ≤ Q := le_trans hbbImpl hPowEqLeSqrt
  have hAddBound_19 : Q * Q ≤ q := Nat.sqrt_le q
  have hMapSubLeIdentity : 4 ≤ Q := by nlinarith
  have realInProof_98 : Q ≤ q' := by rw [hq']; exact (Nat.le_div_iff_mul_le (by omega)).2 hAddBound_19
  have hMulEqHq : Q * q' ≤ q := by rw [hq']; exact Nat.mul_div_le q Q
  have hMulEqBy_74 : q' ≤ 2 * Q := by
    rw [hq']
    apply Nat.div_le_of_le_mul
    have := Nat.lt_succ_sqrt q
    rw [← hQEqAdd, Nat.succ_eq_add_one] at this
    nlinarith
  haveI : NeZero b := ⟨by omega⟩
  haveI : NeZero Q := ⟨by omega⟩
  obtain ⟨I, hI⟩ := hL.1
  obtain ⟨C, SubringSubfieldCondition, hMvPolynomialIdentity_5, hCuImpl, hFinsuppIdentityZMod_3⟩ := finsuppIdentity (ZMod b) I
  have carrierInProof_16 := dependsOnInProof_2 hFinsuppIdentityZMod_3
  obtain ⟨hcoordEach, LamAlgebraicNumbersCondition, hd1Impl, hHcoordEachFinsuppIdentity, hHcoordEachFinsuppIdentity_2⟩ := finsuppIdentity (ZMod Q × ZMod q') (I ∪ SubringSubfieldCondition)
  have hDependsOnIdentity_10 := dependsOnInProof_2 hHcoordEachFinsuppIdentity_2
  have hFinrankEqFinrankPos := Finset.disjoint_union_left.1 hd1Impl
  let zMod_282 : ℕ → ZMod Q × ZMod q' := fun v => (((v % Q : ℕ) : ZMod Q), ((v / Q : ℕ) : ZMod q'))
  have hValCastOfLt_2 : ∀ c, ∃ v, v < Q * q' ∧ zMod_282 v = c ∧ ∀ v', v' < Q * q' → zMod_282 v' = c → v' = v := by
    rintro ⟨a, bbImpl⟩
    have ha := ZMod.val_lt a
    have hbb' := ZMod.val_lt bbImpl
    refine ⟨a.val + Q * bbImpl.val, by nlinarith [Nat.mul_le_mul_left Q hbb'], ?_, ?_⟩
    · simp only [zMod_282, Prod.mk.injEq]
      constructor
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, ZMod.natCast_zmod_val]
      · rw [Nat.add_mul_div_left _ _ (by omega : 0 < Q), Nat.div_eq_of_lt ha, zero_add, ZMod.natCast_zmod_val]
    · intro v' hv' e
      simp only [zMod_282, Prod.mk.injEq] at e
      have e1 : v' % Q = a.val := by rw [← e.1, ZMod.val_cast_of_lt (Nat.mod_lt _ (by omega))]
      have e2 : v' / Q = bbImpl.val := by rw [← e.2, ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul hv')]
      rw [← e1, ← e2, Nat.mod_add_div]
  let AB := submoduleInProof_212 (Q * q') 1 zMod_282 L hcoordEach
  have hZModIdentity_47 : IsUniformLocal AB := submoduleInProof_203 (u := 1) (by simp [ZMod.card]) (by simpa using hMulEqHq) hValCastOfLt_2 hL hHcoordEachFinsuppIdentity
    (indepInProof hI hDependsOnIdentity_10 hFinrankEqFinrankPos.1)
  have hDependsOnIdentity_4 : DependsOn AB ((I ∪ LamAlgebraicNumbersCondition : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := dependsOnSubmodule_4 _ _ _ hI hDependsOnIdentity_10
  let A : MixedSampleSpace → ZMod Q := fun ω => (AB ω).1
  let B : MixedSampleSpace → ZMod q' := fun ω => (AB ω).2
  have hAddIdentity_183 : ∀ ω, (L ω).val < Q * q' → (L ω).val = (A ω).val + Q * (B ω).val := by
    intro ω h
    have h' : (L ω).val < Q * q' * 1 := by simpa using h
    simp only [A, B, AB, submoduleIdentity_41 h', Nat.mod_eq_of_lt h, zMod_282]
    rw [ZMod.val_cast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul h)]
    exact (Nat.mod_add_div _ _).symm
  let X : MixedSampleSpace → ZMod q₀ := fun ω => (((A ω).val + Q * (C ω).val : ℕ) : ZMod q₀)
  let Y : MixedSampleSpace → ZMod q' := fun ω => B ω - (((C ω).val : ℕ) : ZMod q')
  have hMulEqGcdA : IsUniformLocal (pairVariables AB C) := indepIff.2 ⟨hZModIdentity_47, hCuImpl, indepInProof hDependsOnIdentity_4 carrierInProof_16 (by
    rw [Finset.disjoint_union_left]; exact ⟨hMvPolynomialIdentity_5, hFinrankEqFinrankPos.2.symm⟩)⟩
  have hlt : ∀ (a : ZMod Q) (c : ZMod b), a.val + Q * c.val < q₀ := by
    intro a c
    rw [hq₀]
    have h1 := ZMod.val_lt a
    have h2 := ZMod.val_lt c
    nlinarith [Nat.mul_le_mul_left Q h2]
  let G : (ZMod Q × ZMod q') × ZMod b → ZMod q₀ × ZMod q' := fun x =>
    (((x.1.1.val + Q * x.2.val : ℕ) : ZMod q₀), x.1.2 - ((x.2.val : ℕ) : ZMod q'))
  have hG : Function.Injective G := by
    rintro ⟨⟨a, bbImpl⟩, c⟩ ⟨⟨a', hAddEqMatrixIdentity⟩, c'⟩ h
    simp only [G, Prod.mk.injEq] at h
    have e := congrArg ZMod.val h.1
    rw [ZMod.val_cast_of_lt (hlt a c), ZMod.val_cast_of_lt (hlt a' c')] at e
    have hAevalGtElim : 0 < Q := by omega
    have singleIdentity : a.val = a'.val := by
      have := congrArg (· % Q) e
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt a),
        Nat.mod_eq_of_lt (ZMod.val_lt a')] using this
    have polynomialEqMvPolynomial : c.val = c'.val := by
      have := congrArg (· / Q) e
      simpa [Nat.add_mul_div_left _ _ hAevalGtElim, Nat.div_eq_of_lt (ZMod.val_lt a),
        Nat.div_eq_of_lt (ZMod.val_lt a')] using this
    have ha : a = a' := ZMod.val_injective _ singleIdentity
    have hc : c = c' := ZMod.val_injective _ polynomialEqMvPolynomial
    subst ha hc
    have hb' : bbImpl = hAddEqMatrixIdentity := by simpa using h.2
    rw [hb']
  have hcard : Fintype.card ((ZMod Q × ZMod q') × ZMod b) = Fintype.card (ZMod q₀ × ZMod q') := by
    simp only [Fintype.card_prod, ZMod.card, hq₀]
    ring
  let hDLeG := Equiv.ofBijective G ((Fintype.bijective_iff_injective_and_card G).2 ⟨hG, hcard⟩)
  refine ⟨X, Y, submoduleIndep hMulEqGcdA hDLeG, ?_⟩
  intro m _ hmb
  have hm0 : 0 < m := NeZero.pos m
  obtain ⟨GenDirectSumSubmodulesMatrixSubCases, hCommuteIdentity_2, hSubmoduleIdentity_3, hSubEqIffEqAdd, hFinsuppIdentityZMod⟩ := finsuppIdentity (ZMod m) (I ∪ SubringSubfieldCondition ∪ LamAlgebraicNumbersCondition)
  have hDependsOnIdentity_14 := dependsOnInProof_2 hFinsuppIdentityZMod
  obtain ⟨FC, JD, hDBound, hFinsuppIdentityZMod_2, hFinsuppIdentityZMod_4⟩ := finsuppIdentity (ZMod m) (I ∪ SubringSubfieldCondition ∪ LamAlgebraicNumbersCondition ∪ hCommuteIdentity_2)
  have hDependsOnIdentity_8 := dependsOnInProof_2 hFinsuppIdentityZMod_4
  let zMod_279 : ℕ → ZMod m := fun v => (v : ZMod m)
  have measurableInProof_45 : ∀ c : ZMod m, ∃ v, v < m ∧ zMod_279 v = c ∧ ∀ v', v' < m → zMod_279 v' = c → v' = v := by
    intro c
    refine ⟨c.val, ZMod.val_lt c, ZMod.natCast_zmod_val c, fun v' hv' e => ?_⟩
    have h := ZMod.val_cast_of_lt hv'
    rw [← e]
    exact h.symm
  let E := submoduleInProof_212 m (q / m) zMod_279 L GenDirectSumSubmodulesMatrixSubCases
  let HasDerivAtCondition := submoduleInProof_212 m (b / m) zMod_279 C FC
  let E₀ : MixedSampleSpace → ZMod m := fun ω => (((B ω).val : ℕ) : ZMod m) - HasDerivAtCondition ω
  have hIE : Disjoint I hCommuteIdentity_2 := Finset.disjoint_of_subset_left (by intro x hx; simp [hx]) hSubmoduleIdentity_3
  have hCD : Disjoint SubringSubfieldCondition JD := Finset.disjoint_of_subset_left (by intro x hx; simp [hx]) hDBound
  have squarefreeInProof_10 : IsUniformLocal E := submoduleInProof_203 (ZMod.card m) (Nat.mul_div_le q m) measurableInProof_45 hL hSubEqIffEqAdd
    (indepInProof hI hDependsOnIdentity_14 hIE)
  have hZModIdentity_37 : IsUniformLocal HasDerivAtCondition := submoduleInProof_203 (ZMod.card m) (Nat.mul_div_le b m) measurableInProof_45 hCuImpl hFinsuppIdentityZMod_2
    (indepInProof carrierInProof_16 hDependsOnIdentity_8 hCD)
  have detFinThree_13 : DependsOn E ((I ∪ hCommuteIdentity_2 : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := dependsOnSubmodule_4 _ _ _ hI hDependsOnIdentity_14
  have hDependsOnIdentity_9 : DependsOn HasDerivAtCondition ((SubringSubfieldCondition ∪ JD : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := dependsOnSubmodule_4 _ _ _ carrierInProof_16 hDependsOnIdentity_8
  let Z : MixedSampleSpace → (ℤ × ZMod m) × ZMod q' := fun ω => ((lieLeNorm L ω, E ω), B ω)
  have hZIdentity : DependsOn Z ((I ∪ hCommuteIdentity_2 ∪ LamAlgebraicNumbersCondition : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := by
    intro x y h
    have h1 : L x = L y := hI fun i hi => h i (by
      simp only [Finset.coe_union, Set.mem_union] at hi ⊢; tauto)
    have h2 : E x = E y := detFinThree_13 fun i hi => h i (by
      simp only [Finset.coe_union, Set.mem_union] at hi ⊢; tauto)
    have h3 : AB x = AB y := hDependsOnIdentity_4 fun i hi => h i (by
      simp only [Finset.coe_union, Set.mem_union] at hi ⊢; tauto)
    simp only [Z, lieLeNorm, B, h1, h2, h3]
  have cardinalInProof_2 : Disjoint (I ∪ hCommuteIdentity_2 ∪ LamAlgebraicNumbersCondition) (SubringSubfieldCondition ∪ JD) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_union] at h1 h2
    rcases h1 with (h1 | h1) | h1 <;> rcases h2 with h2 | h2
    · exact Finset.disjoint_left.1 hMvPolynomialIdentity_5 h1 h2
    · exact Finset.disjoint_left.1 hDBound (by simp [h1]) h2
    · exact Finset.disjoint_left.1 hSubmoduleIdentity_3 (by simp [h2]) h1
    · exact Finset.disjoint_left.1 hDBound (by simp [h1]) h2
    · exact Finset.disjoint_left.1 hd1Impl (by simp [h2]) h1
    · exact Finset.disjoint_left.1 hDBound (by simp [h1]) h2
  have hIndepIdentity_61 : Indep HasDerivAtCondition Z := indepInProof hDependsOnIdentity_9 hZIdentity cardinalInProof_2.symm
  have hsh := Indep.mvPolynomialDvdAeval hZModIdentity_37 hIndepIdentity_61 fun z => Equiv.subLeft ((((z.2).val : ℕ) : ZMod m))
  have hByIdentity_13 : IsUniformLocal E₀ := hsh.1
  have hIndepIdentity_18 : Indep E₀ Z := hsh.2
  have hIndepIdentity_101 : Indep E₀ (pairVariables (lieLeNorm L) E) :=
    Indep.mono hIndepIdentity_18 (submoduleInjectiveSubmodule E₀) fun ω ω' h => congrArg Prod.fst h
  have hIndepIdentity_106 : Indep E E₀ :=
    (Indep.mono hIndepIdentity_18 (submoduleInjectiveSubmodule E₀) fun ω ω' h => congrArg (fun z => z.1.2) h).symm
  refine ⟨E, E₀, indepIff.2 ⟨squarefreeInProof_10, hByIdentity_13, hIndepIdentity_106⟩, hIndepIdentity_101, ?_⟩
  have hLE : ∀ ω, (L ω).val < m * (q / m) → E ω = ((L ω).val : ZMod m) := by
    intro ω h
    simp only [E, submoduleIdentity_41 h, zMod_279, ZMod.natCast_mod]
  have hZModIdentity_51 : ∀ ω, (C ω).val < m * (b / m) → HasDerivAtCondition ω = ((C ω).val : ZMod m) := by
    intro ω h
    simp only [HasDerivAtCondition, submoduleIdentity_41 h, zMod_279, ZMod.natCast_mod]
  have hY : ∀ ω, (C ω).val ≤ (B ω).val → lieLeNorm Y ω = (((B ω).val - (C ω).val : ℕ) : ℤ) := by
    intro ω h
    have e : Y ω = (((B ω).val - (C ω).val : ℕ) : ZMod q') := by
      simp only [Y]
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
    simp only [lieLeNorm]
    rw [e, ZMod.val_cast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _))]
  have hBuImpl : IsUniformLocal B := submoduleHASubmodule (E := A) (E' := B) hZModIdentity_47
  have hCastPosIdentity : 0 < q := NeZero.pos q
  have hNormEqLtOfLeOfLt_2 : 0 < b := by omega
  have hPosOfNeZeroIdentity_2 : 0 < q' := by omega
  have hMulEqBy_98 : eventProbability (fun ω => Q * q' ≤ (L ω).val) ≤ (m : ℝ) / b := by
    rw [subIdentity_28 hL hMulEqHq]
    apply divLeDivIffLe hCastPosIdentity hNormEqLtOfLeOfLt_2
    have h1 : q - Q * q' < Q := by
      rw [hq', ← Nat.mod_eq_sub_mul_div]
      exact Nat.mod_lt _ (by omega)
    calc (q - Q * q') * b ≤ Q * b := Nat.mul_le_mul_right _ h1.le
      _ ≤ Q * Q := Nat.mul_le_mul_left _ hBMemRoots
      _ ≤ q := hAddBound_19
      _ ≤ m * q := Nat.le_mul_of_pos_left q hm0
  have hmodImpl : ∀ n, n - m * (n / m) ≤ m := fun n => by
    rw [← Nat.mod_eq_sub_mul_div]
    exact (Nat.mod_lt _ hm0).le
  have hMulEqBy_96 : eventProbability (fun ω => m * (q / m) ≤ (L ω).val) ≤ (m : ℝ) / q := by
    rw [subIdentity_28 hL (Nat.mul_div_le q m)]
    exact divLeDivIffLe hCastPosIdentity hCastPosIdentity (Nat.mul_le_mul_right _ (hmodImpl q))
  have hPowEqMulLeMulOfNonnegLeft_2 : b ≤ q := by nlinarith
  have hValCastOfLt : (m : ℝ) / q ≤ (m : ℝ) / b :=
    divLeDivIffLe hCastPosIdentity hNormEqLtOfLeOfLt_2 (Nat.mul_le_mul_left _ hPowEqMulLeMulOfNonnegLeft_2)
  have hMulEqBy_77 : eventProbability (fun ω => m * (b / m) ≤ (C ω).val) ≤ (m : ℝ) / b := by
    rw [subIdentity_28 hCuImpl (Nat.mul_div_le b m)]
    exact divLeDivIffLe hNormEqLtOfLeOfLt_2 hNormEqLtOfLeOfLt_2 (Nat.mul_le_mul_right _ (hmodImpl b))
  have hByIdentity_205 : eventProbability (fun ω => (B ω).val < (C ω).val) ≤ (m : ℝ) / b := by
    refine (measureRealMonoMeasureNeTopLe fun ω h => lt_trans h (ZMod.val_lt (C ω))).trans ?_
    rw [rangeIdentityRangeLt hBuImpl (le_trans hBMemRoots realInProof_98)]
    apply divLeDivIffLe hPosOfNeZeroIdentity_2 hNormEqLtOfLeOfLt_2
    calc b * b = b ^ 2 := by ring
      _ ≤ q' := le_trans hPowEqLeSqrt realInProof_98
      _ ≤ m * q' := Nat.le_mul_of_pos_left q' hm0
  have hMulEqBy_101 : eventProbability (fun ω => (C ω).val < 2 * k) ≤ 2 * (k : ℝ) / b := by
    by_cases h : 2 * k ≤ b
    · rw [rangeIdentityRangeLt hCuImpl h]
      push_cast
      rfl
    · refine (oneBound_8 _).trans ?_
      rw [le_div_iff₀ (by exact_mod_cast hNormEqLtOfLeOfLt_2)]
      have : (b : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : b ≤ 2 * k)
      linarith
  have hLogIdentity_46 : 0 ≤ (m : ℝ) / b := by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine (measureRealMonoMeasureNeTopLe fun ω h => ?_).trans hMulEqBy_96
    by_contra hc
    push_neg at hc
    exact h (by rw [hLE ω hc]; simp [submoduleInProof_2, lieLeNorm])
  · have hSubmoduleIdentity_60 : ∀ ω, (C ω).val ≤ (B ω).val → (C ω).val < m * (b / m) → E₀ ω = submoduleInProof_2 m (lieLeNorm Y) ω := by
      intro ω h1 h2
      show (((B ω).val : ℕ) : ZMod m) - HasDerivAtCondition ω = ((lieLeNorm Y ω : ℤ) : ZMod m)
      rw [hZModIdentity_51 ω h2, hY ω h1, Int.cast_natCast, Nat.cast_sub h1]
    refine (measureRealMonoMeasureNeTopLe (B := fun ω => (B ω).val < (C ω).val ∨ m * (b / m) ≤ (C ω).val)
      fun ω h => ?_).trans ?_
    · by_contra hc
      push_neg at hc
      exact h (hSubmoduleIdentity_60 ω hc.1 hc.2)
    · have h := addBound_33 (fun ω => (B ω).val < (C ω).val) (fun ω => m * (b / m) ≤ (C ω).val)
      have e : 3 * (m : ℝ) / b = 3 * ((m : ℝ) / b) := by ring
      rw [e]
      linarith
  · intro v hvImpl
    have hMulStrictBound_5 : ∀ ω, (L ω).val < Q * q' → (L ω).val < m * (q / m) → (C ω).val < m * (b / m) →
        (C ω).val ≤ (B ω).val → 2 * k ≤ (C ω).val →
        E ω - ((Q + v : ℕ) : ZMod m) * E₀ ω = submoduleInProof_2 m (lieLeNorm (mvPolynomialPolynomial_2 X fun ω' => -(v : ℤ) * lieLeNorm Y ω')) ω := by
      intro ω h1 h2 h3 h4 h5
      have hl := hAddIdentity_183 ω h1
      have hZModIdentity_36 : (B ω).val < q' := ZMod.val_lt _
      have hInrGt_2 : v * ((B ω).val - (C ω).val) ≤ (A ω).val + Q * (C ω).val := by
        have hs : (B ω).val - (C ω).val ≤ q' := by omega
        have i1Impl : v * ((B ω).val - (C ω).val) ≤ k * q' := Nat.mul_le_mul hvImpl hs
        have i2Impl : k * q' ≤ k * (2 * Q) := Nat.mul_le_mul_left k hMulEqBy_74
        have i3Impl : k * (2 * Q) ≤ Q * (C ω).val := by nlinarith
        omega
      have hN : (A ω).val + Q * (C ω).val - v * ((B ω).val - (C ω).val) < q₀ :=
        lt_of_le_of_lt (Nat.sub_le _ _) (hlt (A ω) (C ω))
      have hsh : mvPolynomialPolynomial_2 X (fun ω' => -(v : ℤ) * lieLeNorm Y ω') ω =
          (((A ω).val + Q * (C ω).val - v * ((B ω).val - (C ω).val) : ℕ) : ZMod q₀) := by
        show X ω + ((-(v : ℤ) * lieLeNorm Y ω : ℤ) : ZMod q₀) = _
        rw [hY ω h4, Nat.cast_sub hInrGt_2]
        simp only [X]
        push_cast
        ring
      have hR : submoduleInProof_2 m (lieLeNorm (mvPolynomialPolynomial_2 X fun ω' => -(v : ℤ) * lieLeNorm Y ω')) ω =
          (((A ω).val + Q * (C ω).val - v * ((B ω).val - (C ω).val) : ℕ) : ZMod m) := by
        show ((((mvPolynomialPolynomial_2 X (fun ω' => -(v : ℤ) * lieLeNorm Y ω') ω).val : ℕ) : ℤ) : ZMod m) = _
        rw [hsh, ZMod.val_cast_of_lt hN, Int.cast_natCast]
      rw [hR, hLE ω h2]
      show ((L ω).val : ZMod m) - ((Q + v : ℕ) : ZMod m) * ((((B ω).val : ℕ) : ZMod m) - HasDerivAtCondition ω) = _
      rw [hZModIdentity_51 ω h3, hl, Nat.cast_sub hInrGt_2, Nat.cast_mul, Nat.cast_sub h4]
      push_cast
      ring
    refine (measureRealMonoMeasureNeTopLe (B := fun ω => (((Q * q' ≤ (L ω).val ∨ m * (q / m) ≤ (L ω).val) ∨
        m * (b / m) ≤ (C ω).val) ∨ (B ω).val < (C ω).val) ∨ (C ω).val < 2 * k) fun ω h => ?_).trans ?_
    · by_contra hc
      push_neg at hc
      exact h (hMulStrictBound_5 ω hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2 hc.1.2 hc.2)
    · have h1 := addBound_33 (fun ω => ((Q * q' ≤ (L ω).val ∨ m * (q / m) ≤ (L ω).val) ∨
        m * (b / m) ≤ (C ω).val) ∨ (B ω).val < (C ω).val) (fun ω => (C ω).val < 2 * k)
      have h2 := addBound_33 (fun ω => (Q * q' ≤ (L ω).val ∨ m * (q / m) ≤ (L ω).val) ∨
        m * (b / m) ≤ (C ω).val) (fun ω => (B ω).val < (C ω).val)
      have h3 := addBound_33 (fun ω => Q * q' ≤ (L ω).val ∨ m * (q / m) ≤ (L ω).val)
        (fun ω => m * (b / m) ≤ (C ω).val)
      have h4 := addBound_33 (fun ω => Q * q' ≤ (L ω).val) (fun ω => m * (q / m) ≤ (L ω).val)
      beta_reduce at h1 h2 h3 h4
      have e : (6 * (m : ℝ) + 2 * k) / b = 6 * ((m : ℝ) / b) + 2 * (k : ℝ) / b := by ring
      rw [e]
      linarith


end ZeroFreeHalfPlane
