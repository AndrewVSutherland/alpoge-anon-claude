import P.CanonicalClassInequality.NodeLengthInequality.Points
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod
import P.CanonicalClassInequality.NodeLengthInequality.FinrankPos

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

theorem pointsCondition_3 : PointsCondition_3 := by
  intro evalEqPow _ spanUniv_33 L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP ρ η hspanImpl hind
  classical
  have := hB.char
  have h2 : b.1 (2 : Ω) = 1 := by
    have h := b.2.1 (2 : L) two_ne_zero
    rwa [map_ofNat] at h
  have memComplSingletonIff : (2 : Ω) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
  have hfin : Module.Finite Ω (X.R 2 0) := by
    rw [← hspanImpl]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range η)
  have submoduleSpanInProof_52 := SubmoduleSpanCondition_12.weierstrassPIdentity evalEqPow hB hM hP hfin
  have hρ : finrank Ω (X.R 2 0) = ρ := by
    rw [← hspanImpl, finrank_span_eq_card hind, Fintype.card_fin]
  have hch : ∀ β : S.endInProof, ∃ (c : Ω) (y y' : PlaceImpl Ω F), M.Over y β ∧ M.Over y' β ∧ (β ∈ P → c ≠ 0 ∧ b.1 c < 1 ∧
      M.par β * M.par (S.topInProof β) = algebraMap Ω F c ∧ ∀ a ∈ M.idealMvPowerSeries β, ((∃ a' ∈ M.idealMvPowerSeries β, ∃ a'' ∈ M.idealMvPowerSeries β,
        a = M.par β * a' + M.par (S.topInProof β) * a'') ↔ b.1 (y.val a + y'.val a) ≤ b.1 c)) := by
    intro β
    by_cases hβ : β ∈ P
    · obtain ⟨c, hc0, hc1, hc⟩ := (hM.par β).2.2 (hP.sub hβ)
      obtain ⟨y, y', -, hy, hy', -, hiff, -⟩ := spanUniv_33 L Ω F t hB X b S M hM.pre β (hP.sub hβ) c hc
      exact ⟨c, y, y', hy, hy', fun _ => ⟨hc0, hc1, hc, hiff⟩⟩
    · obtain ⟨x, hx⟩ := hM.hitImpl β
      exact ⟨1, x, x, hx, hx, fun h => absurd h hβ⟩
  choose c y y' hy hy' hcyImpl using hch
  let mu : S.endInProof → F → Ω := fun β q => (y β).val (q * M.gen X β ^ 2) + (y' β).val (q * M.gen X β ^ 2)
  have hCastAdd_4 : ∀ β {n : ℕ} (a : Fin n → Ω) (q : Fin n → F), (∀ i, q i ∈ X.R 2 0) →
      mu β (∑ i, a i • q i) = ∑ i, a i * mu β (q i) := by
    intro β n a q hq
    simp only [mu]
    rw [SubmoduleSpanCondition_12.algebraMapEqSum evalEqPow hB hM (hy β) _ a q hq, SubmoduleSpanCondition_12.algebraMapEqSum evalEqPow hB hM (hy' β) _ a q hq,
      ← Finset.sum_add_distrib]
    simp only [mul_add]
  have hMulIdentity_450 : ∀ β (a : Ω) q, q ∈ X.R 2 0 → mu β (a • q) = a * mu β q := by
    intro β a q hq
    simpa using hCastAdd_4 β (n := 1) (fun _ => a) (fun _ => q) fun _ => hq
  have hAddIdentity_196 : ∀ β q q', q ∈ X.R 2 0 → q' ∈ X.R 2 0 → mu β (q + q') = mu β q + mu β q' := by
    intro β q q' hq hq'
    have := hCastAdd_4 β (n := 2) (fun _ => 1) ![q, q'] fun i => by fin_cases i <;> simpa
    simpa [Fin.sum_univ_two] using this
  have hSubIdentity_39 : ∀ β q q', q ∈ X.R 2 0 → q' ∈ X.R 2 0 → mu β (q - q') = mu β q - mu β q' := by
    intro β q q' hq hq'
    have := hCastAdd_4 β (n := 2) ![1, -1] ![q, q'] fun i => by fin_cases i <;> simpa
    simpa [Fin.sum_univ_two, sub_eq_add_neg] using this
  have hSSupIdentity_2 : ∀ β q, q ∈ X.R 2 0 → b.1 (mu β q) ≤ sSupInProof X 2 b.1 q :=
    fun β q hq => SubmoduleSpanCondition_12.logHeightLeLog evalEqPow hB hM submoduleSpanInProof_52 hq (hy β) (hy' β)
  have hI : ∀ β ∈ P, ∀ q ∈ X.R 2 0, sSupInProof X 2 b.1 q ≤ 1 → ((∃ a' ∈ M.idealMvPowerSeries β, ∃ a'' ∈ M.idealMvPowerSeries β,
      q * M.gen X β ^ 2 = M.par β * a' + M.par (S.topInProof β) * a'') ↔ b.1 (mu β q) ≤ b.1 (c β)) :=
    fun β hβ q hq hn => (hcyImpl β hβ).2.2.2 _ (SubmoduleSpanCondition_12.genMembership_2 evalEqPow hB hM hq hn β)
  let en : Fin P.card ≃ P := P.equivFin.symm
  have residueEqZero_2 : ∀ β ∈ P, ∃ m, (en m : S.endInProof) = β := fun β hβ => ⟨en.symm ⟨β, hβ⟩, by simp⟩
  have transcendentalAlgebraMap_9 : ∀ i : Fin P.card, ∃ φ : F, φ ∈ X.R 2 0 ∧ sSupInProof X 2 b.1 φ ≤ 1 ∧
      ∀ j, b.1 (mu (en j) φ - if j = i then 2 else 0) < 1 := by
    intro i
    obtain ⟨φ, hφ, hn, hvImpl⟩ := hP.free (en i) (en i).2
    refine ⟨φ, hφ, hn, fun j => ?_⟩
    have ha := SubmoduleSpanCondition_12.genMembership_2 evalEqPow hB hM hφ hn (en j)
    have e1 := (hM.value _ _ ha).2 _ (hy (en j))
    have e2 := (hM.value _ _ ha).2 _ (hy' (en j))
    have hValuationIff : ((en j : S.endInProof) = en i) ↔ j = i := ⟨fun h => en.injective (Subtype.ext h), fun h => h ▸ rfl⟩
    rw [hvImpl (en j) (en j).2] at e1 e2
    simp only [hValuationIff] at e1 e2
    have e : mu (en j) φ - (if j = i then 2 else 0) =
        ((y (en j)).val (φ * M.gen X (en j) ^ 2) - algebraMap L Ω (if j = i then 1 else 0)) +
          ((y' (en j)).val (φ * M.gen X (en j) ^ 2) - algebraMap L Ω (if j = i then 1 else 0)) := by
      simp only [mu]
      split_ifs <;> simp only [map_one, map_zero] <;> ring
    rw [e]
    exact b.1.map_add_lt e1 e2
  choose φ hRangeMembership hSSupIdentity incInProof using transcendentalAlgebraMap_9
  let G : Matrix (Fin P.card) (Fin P.card) Ω := fun i j => (2 : Ω)⁻¹ * mu (en j) (φ i)
  have hG : ∀ i j, b.1 (G i j - (1 : Matrix (Fin P.card) (Fin P.card) Ω) i j) < 1 := by
    intro i j
    have e : G i j - (1 : Matrix (Fin P.card) (Fin P.card) Ω) i j =
        (2 : Ω)⁻¹ * (mu (en j) (φ i) - if j = i then 2 else 0) := by
      rw [Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp only [G, ↓reduceIte]
        rw [mul_sub, inv_mul_cancel₀ memComplSingletonIff]
      · simp only [G, hij, Ne.symm hij, ↓reduceIte, sub_zero]
    rw [e, map_mul, map_inv₀, h2, inv_one, one_mul]
    exact incInProof i j
  have hDetEqBy : ∀ i j, b.1 (G i j) ≤ 1 := fun i j => by
    have := b.1.map_add (G i j - (1 : Matrix (Fin P.card) (Fin P.card) Ω) i j)
      ((1 : Matrix (Fin P.card) (Fin P.card) Ω) i j)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (hG i j).le (SubmoduleSpanCondition_12.matrixLeOne_5 b.1 i j))
  have hdetImpl := SubmoduleSpanCondition_12.detEqOne_3 b.1 G hG
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.2 fun h => by rw [h, map_zero] at hdetImpl; exact zero_ne_one hdetImpl
  have hinv := SubmoduleSpanCondition_12.oneBound_85 b.1 G hDetEqBy hdetImpl
  let E : Fin P.card → F := fun i => ∑ j, G⁻¹ i j • φ j
  have hAlgebraMapMembership : ∀ i, E i ∈ X.R 2 0 := fun i => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hRangeMembership j)
  have hAddBound_21 : ∀ i, sSupInProof X 2 b.1 (E i) ≤ 1 := fun i => by
    refine (SubmoduleSpanCondition_12.infinitePlaceLeLogHeight b.1 submoduleSpanInProof_52 _ _ fun j => Submodule.smul_mem _ _ (hRangeMembership j)).trans
      (Finset.sup_le fun j _ => ?_)
    rw [SubmoduleSpanCondition_12.smulEqMatrix b.1 submoduleSpanInProof_52 _ (hRangeMembership j)]
    exact (mul_le_of_le_one_left zero_le (hinv i j)).trans (hSSupIdentity j)
  have hCastAdd_3 : ∀ i m, mu (en m) (E i) = if i = m then 2 else 0 := by
    intro i m
    rw [hCastAdd_4 _ _ _ hRangeMembership]
    have e : ∀ j, G⁻¹ i j * mu (en m) (φ j) = 2 * (G⁻¹ i j * G j m) := fun j => by
      simp only [G]
      field_simp
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, ← Matrix.mul_apply, Matrix.nonsing_inv_mul G hunit,
      Matrix.one_apply]
    split_ifs <;> simp
  let W' : Submodule Ω F :=
    { carrier := {q | q ∈ X.R 2 0 ∧ ∀ β ∈ P, mu β q = 0}
      add_mem' := fun {q q'} hq hq' => ⟨Submodule.add_mem _ hq.1 hq'.1, fun β hβ => by
        rw [hAddIdentity_196 β q q' hq.1 hq'.1, hq.2 β hβ, hq'.2 β hβ, add_zero]⟩
      zero_mem' := ⟨Submodule.zero_mem _, fun β _ => by
        simpa using hMulIdentity_450 β 0 0 (Submodule.zero_mem _)⟩
      smul_mem' := fun a q hq => ⟨Submodule.smul_mem _ _ hq.1, fun β hβ => by
        rw [hMulIdentity_450 β a q hq.1, hq.2 β hβ, mul_zero]⟩ }
  have hCastAdd_2 : W' ≤ X.R 2 0 := fun q hq => hq.1
  obtain ⟨r, s, e, e', constantZeroNumberField, -, appendInProof_8⟩ :=
    (evalEqPow.spanRange_3.norm Ω F F b.1).sub (sSupInProof X 2 b.1) (X.R 2 0) W' submoduleSpanInProof_52 hCastAdd_2
  have he := SubmoduleSpanCondition_12.appendInProof_2 b.1 appendInProof_8
  have heW : ∀ l, e l ∈ W' := fun l => constantZeroNumberField ▸ Submodule.subset_span ⟨l, rfl⟩
  let h : Fin (P.card + r) → F := Fin.append E e
  have hHMemR : ∀ i, h i ∈ X.R 2 0 := fun i => by
    induction i using Fin.addCases with
    | left i => simpa [h] using hAlgebraMapMembership i
    | right l => simpa [h] using (heW l).1
  have hcoord : ∀ (a : Fin (P.card + r) → Ω) m, mu (en m) (∑ i, a i • h i) = 2 * a (Fin.castAdd r m) := by
    intro a m
    rw [hCastAdd_4 _ _ _ hHMemR, Fin.sum_univ_add]
    simp only [h, Fin.append_left, Fin.append_right, hCastAdd_3, (heW _).2 _ (en m).2, mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single m (fun i _ hi => by simp [hi]) (by simp)]
    simp [mul_comm]
  have hSSupEqBy_2 : UnivSupCondition b.1 (sSupInProof X 2 b.1) h := by
    refine SubmoduleSpanCondition_12.leAntisymmSmulMem b.1 submoduleSpanInProof_52 h hHMemR (fun i => ?_) (fun a i => ?_)
    · induction i using Fin.addCases with
      | left i => simpa [h] using hAddBound_21 i
      | right l => simp [h, he.apply l]
    · have hvImpl : ∑ j, a j • h j ∈ X.R 2 0 := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hHMemR j)
      have hleft : ∀ m, b.1 (a (Fin.castAdd r m)) ≤ sSupInProof X 2 b.1 (∑ j, a j • h j) := fun m => by
        have := hSSupIdentity_2 (en m) _ hvImpl
        rwa [hcoord, map_mul, h2, one_mul] at this
      induction i using Fin.addCases with
      | left m => exact hleft m
      | right l =>
        have hEImpl : ∑ m, a (Fin.castAdd r m) • E m ∈ X.R 2 0 :=
          Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (hAlgebraMapMembership m)
        have heImpl : ∑ l, a (Fin.natAdd P.card l) • e l = ∑ j, a j • h j - ∑ m, a (Fin.castAdd r m) • E m := by
          rw [Fin.sum_univ_add]
          simp [h]
        refine (SubmoduleSpanCondition_12.sumBound_7 b.1 he (fun l => a (Fin.natAdd P.card l)) l).trans ?_
        rw [heImpl]
        refine (SubmoduleSpanCondition_12.coordLeWithZero b.1 submoduleSpanInProof_52 hvImpl hEImpl).trans (max_le le_rfl ?_)
        refine (SubmoduleSpanCondition_12.infinitePlaceLeLogHeight b.1 submoduleSpanInProof_52 _ _ fun m => Submodule.smul_mem _ _ (hAlgebraMapMembership m)).trans
          (Finset.sup_le fun m _ => ?_)
        rw [SubmoduleSpanCondition_12.smulEqMatrix b.1 submoduleSpanInProof_52 _ (hAlgebraMapMembership m)]
        exact (mul_le_of_le_one_right zero_le (hAddBound_21 m)).trans (hleft m)
  have hSubmoduleIdentity_86 : Submodule.span Ω (Set.range h) = X.R 2 0 := by
    apply le_antisymm
    · exact Submodule.span_le.2 (Set.range_subset_iff.2 hHMemR)
    · intro q hq
      have hsum : ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m ∈ X.R 2 0 :=
        Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (hAlgebraMapMembership m)
      have hPolynomialConditionIdentity : q - ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m ∈ W' := by
        refine ⟨Submodule.sub_mem _ hq hsum, fun β hβ => ?_⟩
        obtain ⟨m, rfl⟩ := residueEqZero_2 β hβ
        rw [hSubIdentity_39 _ _ _ hq hsum, hCastAdd_4 _ _ _ hAlgebraMapMembership]
        simp only [hCastAdd_3]
        rw [Finset.sum_eq_single m (fun i _ hi => by simp [hi]) (by simp)]
        simp only [↓reduceIte]
        field_simp
        ring
      rw [← constantZeroNumberField] at hPolynomialConditionIdentity
      have e1 : q = (q - ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m) + ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m := by
        abel
      have hsub : Set.range e ⊆ Set.range h := Set.range_subset_iff.2 fun l => ⟨Fin.natAdd P.card l, by simp [h]⟩
      rw [e1]
      refine Submodule.add_mem _ (Submodule.span_mono hsub hPolynomialConditionIdentity) (Submodule.sum_mem _ fun m _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castAdd r m, by simp [h]⟩))
  have hcountImpl : ρ = P.card + r := by
    rw [← hρ]
    exact PeriodPairMatrixPrimData.finrankIdentity_3 hSSupEqBy_2 hSubmoduleIdentity_86
  have hpos : 0 < P.card + r := hcountImpl ▸ hρ ▸ SubmoduleSpanCondition_12.finrankPos_5 evalEqPow hg
  subst hcountImpl
  let η' : Fin (P.card + r) → F := Fin.append (fun m => c (en m) • E m) e
  let w : Fin (P.card + r) → Ω := Fin.append (fun m => c (en m)) fun _ => 1
  let io : S.endInProof → Fin (P.card + r) := fun β =>
    if hβ : β ∈ P then Fin.castAdd r (en.symm ⟨β, hβ⟩)
    else if hβ' : S.topInProof β ∈ P then Fin.castAdd r (en.symm ⟨S.topInProof β, hβ'⟩) else ⟨0, hpos⟩
  have hc0 : ∀ m, c (en m) ≠ 0 := fun m => (hcyImpl _ (en m).2).1
  have hMulEqMapDiv : (fun j => (w j)⁻¹ • η' j) = h := by
    funext j
    induction j using Fin.addCases with
    | left m => simp [w, η', h, inv_smul_smul₀ (hc0 m)]
    | right l => simp [w, η', h]
  have hLinearIndependentEqBy_23 : LinearIndependent Ω η' := by
    have := hSSupEqBy_2.linearIndependentGtPow.units_smul (Fin.append (fun m => Units.mk0 (c (en m)) (hc0 m)) fun _ => 1)
    convert this using 1
    funext j
    induction j using Fin.addCases with
    | left m => simp [η', h]
    | right l => simp [η', h]
  have hCastAdd : ∀ i, η' i ∈ X.R 2 0 := fun i => by
    induction i using Fin.addCases with
    | left m => simpa [η'] using Submodule.smul_mem _ _ (hAlgebraMapMembership m)
    | right l => simpa [η'] using (heW l).1
  have hCastAddIdentity_2 : ∀ m, io (en m) = Fin.castAdd r m := fun m => by simp [io, (en m).2]
  obtain ⟨m, hDetNeHprod, hm⟩ := SubmoduleSpanCondition_12.isUnitEqFinsupp η η' hind hLinearIndependentEqBy_23 fun i => hspanImpl ▸ hCastAdd i
  refine ⟨m, w, io, hDetNeHprod, ?_⟩
  rw [hm]
  refine ⟨?_, ?_, SubmoduleSpanCondition_12.cardGt_3 evalEqPow hB hM hP, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hMulEqMapDiv]
    exact hSSupEqBy_2
  · refine SubmoduleSpanCondition_12.expLen_2 b.1 _ η' hLinearIndependentEqBy_23 (fun i => ?_) ?_
    · induction i using Fin.addCases with
      | left m =>
        have hn : sSupInProof X 2 b.1 (c (en m) • E m) ≤ 1 := by
          rw [SubmoduleSpanCondition_12.smulEqMatrix b.1 submoduleSpanInProof_52 _ (hAlgebraMapMembership m)]
          exact (mul_le_of_le_one_right zero_le (hAddBound_21 m)).trans (hcyImpl _ (en m).2).2.1.le
        simp only [η', Fin.append_left]
        refine ⟨Submodule.smul_mem _ _ (hAlgebraMapMembership m), hn, fun β hβ =>
          (hI β hβ _ (Submodule.smul_mem _ _ (hAlgebraMapMembership m)) hn).2 ?_⟩
        obtain ⟨m', rfl⟩ := residueEqZero_2 β hβ
        rw [hMulIdentity_450 _ _ _ (hAlgebraMapMembership m), hCastAdd_3]
        split_ifs with hmm
        · subst hmm
          rw [map_mul, h2, mul_one]
        · rw [mul_zero, map_zero]
          exact zero_le
      | right l =>
        simp only [η', Fin.append_right]
        refine ⟨(heW l).1, (he.apply l).le, fun β hβ => (hI β hβ _ (heW l).1 (he.apply l).le).2 ?_⟩
        rw [(heW l).2 β hβ, map_zero]
        exact zero_le
    · rintro q ⟨hq, hn, evalRenameInProof⟩
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (show q ∈ Submodule.span Ω (Set.range h)
        by rw [hSubmoduleIdentity_86]; exact hq)
      have ha : ∀ i, b.1 (a i) ≤ 1 := fun i => (SubmoduleSpanCondition_12.sumBound_7 b.1 hSSupEqBy_2 a i).trans hn
      have hac : ∀ m, b.1 (a (Fin.castAdd r m)) ≤ b.1 (c (en m)) := fun m => by
        have := (hI _ (en m).2 _ hq hn).1 (evalRenameInProof _ (en m).2)
        rwa [hcoord, map_mul, h2, one_mul] at this
      refine ⟨Fin.append (fun m => a (Fin.castAdd r m) / c (en m)) fun l => a (Fin.natAdd P.card l),
        fun i => ?_, ?_⟩
      · induction i using Fin.addCases with
        | left m =>
          simp only [Fin.append_left]
          rw [map_div₀]
          exact div_le_one_of_le₀ (hac m) zero_le
        | right l => simpa using ha _
      · rw [Fin.sum_univ_add, Fin.sum_univ_add]
        simp only [η', h, Fin.append_left, Fin.append_right, smul_smul, div_mul_cancel₀ _ (hc0 _)]
  · intro β
    by_cases hβ : β ∈ P
    · have hβ' := SubmoduleSpanCondition_12.cardGt_3 evalEqPow hB hM hP β hβ
      have hIsOpenIdentity : S.topInProof (S.topInProof β) ∈ P := by rw [S.hTopIdentity]; exact hβ
      simp only [io, hβ, hβ', hIsOpenIdentity, dite_true, dite_false]
      congr 2
      exact Subtype.ext (S.hTopIdentity β)
    · by_cases hβ' : S.topInProof β ∈ P
      · simp [io, hβ, hβ']
      · simp [io, hβ, hβ', S.hTopIdentity]
  · intro β hβ β' hβ' inlInProof_59
    rw [Finset.mem_coe] at hβ hβ'
    simp only [io, hβ, hβ', ↓reduceDIte] at inlInProof_59
    exact congrArg Subtype.val (en.symm.injective (Fin.castAdd_injective _ _ inlInProof_59))
  · intro β hβ
    obtain ⟨m, rfl⟩ := residueEqZero_2 β hβ
    rw [hCastAddIdentity_2]
    simpa [w] using (hcyImpl _ (en m).2).2.2.1
  · intro j hj
    induction j using Fin.addCases with
    | left m => exact absurd (hCastAddIdentity_2 m) (hj _ (en m).2)
    | right l => simp [w]
  · intro β hβ j
    obtain ⟨m, rfl⟩ := residueEqZero_2 β hβ
    rw [congrFun hMulEqMapDiv j, hCastAddIdentity_2]
    have hFormallyUnramified := SubmoduleSpanCondition_12.genMembership_2 evalEqPow hB hM (hHMemR j) (hSSupEqBy_2.apply j).le (en m)
    have hz : h j * M.gen X (en m) ^ 2 - (if j = Fin.castAdd r m then 1 else 0) ∈ M.idealMvPowerSeries (en m) := by
      split_ifs
      · exact SubmoduleSpanCondition_12.subMembership_25 evalEqPow hFormallyUnramified (SubmoduleSpanCondition_12.mapOneAlgebraMapMem evalEqPow _)
      · rw [sub_zero]
        exact hFormallyUnramified
    refine ((hcyImpl _ (en m).2).2.2.2 _ hz).2 ?_
    have hCastAddIdentity_3 : mu (en m) (h j) = if j = Fin.castAdd r m then 2 else 0 := by
      induction j using Fin.addCases with
      | left i => simp [h, hCastAdd_3]
      | right l =>
        simp only [h, Fin.append_right, (heW l).2 _ (en m).2]
        rw [eq_comm, ite_eq_right_iff]
        intro hh
        have := congrArg Fin.val hh
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
    have hvImpl : ∀ x : PlaceImpl Ω F, M.Over x (en m) →
        x.val (h j * M.gen X (en m) ^ 2 - if j = Fin.castAdd r m then 1 else 0) =
          x.val (h j * M.gen X (en m) ^ 2) - if j = Fin.castAdd r m then 1 else 0 := by
      intro x hx
      split_ifs
      · rw [x.valuationBound_11 evalEqPow.aevalEqAlgebraMap (hFormallyUnramified.1 x hx) ((SubmoduleSpanCondition_12.mapOneAlgebraMapMem evalEqPow _).1 x hx), x.valuationEqOne evalEqPow.aevalEqAlgebraMap]
      · rw [sub_zero, sub_zero]
    rw [hvImpl _ (hy _), hvImpl _ (hy' _)]
    have e2 : (y (en m)).val (h j * M.gen X (en m) ^ 2) + (y' (en m)).val (h j * M.gen X (en m) ^ 2) =
        if j = Fin.castAdd r m then 2 else 0 := hCastAddIdentity_3
    rw [show ∀ u u' z : Ω, (u - z) + (u' - z) = (u + u') - 2 * z from fun u u' z => by ring, e2]
    split_ifs <;> norm_num

end Arithmetic.Parshin.CanonicalClassInequality
