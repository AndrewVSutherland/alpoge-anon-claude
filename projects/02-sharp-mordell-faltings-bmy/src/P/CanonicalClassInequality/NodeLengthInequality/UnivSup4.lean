import P.CanonicalClassInequality.NodeLengthInequality.ArithmeticFixedDegreeCondition
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

namespace RangeBoundTopCondition_4

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}


theorem iffUnfoldNegLeNegIff_2 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : logLeNatAbs x ≤ logLeNatAbs y ↔ y ≤ x := by
  unfold logLeNatAbs
  rw [neg_le_neg_iff, Real.log_le_log_iff (by exact_mod_cast hy) (by exact_mod_cast hx)]
  exact_mod_cast Iff.rfl

theorem expLeAdd {r : ℕ} (v : Fin r → Ω) : ∑ i, v i • (1 : Matrix (Fin r) (Fin r) Ω) i = v := by
  ext j
  simp [Finset.sum_apply, Matrix.one_apply]

theorem maxNonneg_9 (s δ J : ℝ) (hδ : 0 < δ) (hJImpl : -s < J) :
    ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ s + q * J ∧ s + q * J ≤ max 0 s + δ := by
  by_cases hs : 0 ≤ s
  · exact ⟨0, le_rfl, zero_le_one, by simpa using hs, by simp [hs, hδ.le]⟩
  replace hs := not_le.1 hs
  have hJ0Impl : 0 < J := by linarith
  have ha : -s / J < min 1 ((-s + δ) / J) := by
    refine lt_min ?_ ?_
    · rw [div_lt_one hJ0Impl]; exact hJImpl
    · exact div_lt_div_of_pos_right (by linarith) hJ0Impl
  obtain ⟨q, hq1Impl, hq2Impl⟩ := exists_rat_btwn ha
  have h1 : -s < q * J := by rwa [div_lt_iff₀ hJ0Impl] at hq1Impl
  have h2 : (q : ℝ) * J < -s + δ := by
    have := (lt_min_iff.1 hq2Impl).2
    rwa [lt_div_iff₀ hJ0Impl] at this
  have h0 : (0 : ℝ) < q := lt_trans (div_pos (by linarith) hJ0Impl) hq1Impl
  refine ⟨q, by exact_mod_cast h0.le, by exact_mod_cast (lt_min_iff.1 hq2Impl).1.le, by linarith, ?_⟩
  rw [max_eq_left hs.le]
  linarith

theorem subIff_3 (c : L) : t - algebraMap L Ω c ∈ (GenElimCondition.numberFieldEqOne : GenElimCondition L t).1 := by
  have h := (⊥ : IntermediateField L⟮t⟯ Ω).algebraMap_mem
    ((⟨t, IntermediateField.mem_adjoin_simple_self L t⟩ : L⟮t⟯) - ⟨algebraMap L Ω c, L⟮t⟯.algebraMap_mem c⟩)
  simp only [map_sub] at h
  exact h

theorem cIdentity_77 (b : FieldPointAbsoluteValueStrictData L t) {c c' : L} (h : b.1 (t - algebraMap L Ω c) < 1)
    (h' : b.1 (t - algebraMap L Ω c') < 1) : c = c' := by
  by_contra hNeInProof
  have e := b.algebraMapEqOne (sub_ne_zero.2 (Ne.symm hNeInProof))
  have : b.1 (algebraMap L Ω (c' - c)) < 1 := by
    have : algebraMap L Ω (c' - c) = (t - algebraMap L Ω c) - (t - algebraMap L Ω c') := by
      rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (b.1.map_sub _ _) (max_lt h h')
  exact absurd e this.ne

theorem existsCardAlgebraMap (hB : ElimInrCondition L t) (aevalEqZero : BothOffVData L t) {p : FieldPointAbsoluteValueStrictData L t → Prop} (hp : CharZeroIsHomogeneousCondition p) (J : ℕ) :
    ∃ T : Finset L, T.card = J ∧ ∀ c ∈ T, ∀ b : FieldPointAbsoluteValueStrictData L t, b.1 (t - algebraMap L Ω c) < 1 → p b := by
  obtain ⟨s, hs⟩ := aevalEqZero.finite GenElimCondition.numberFieldEqOne p hp
  have hfin : {c : L | ∃ b' ∈ s, b'.1 (t - algebraMap L Ω c) < 1}.Finite := by
    have h1 : (⋃ b' ∈ (s : Set (FieldPointAbsoluteValueStrictData L t)), {c : L | b'.1 (t - algebraMap L Ω c) < 1}).Finite :=
      s.finite_toSet.biUnion fun b' _ => Set.Subsingleton.finite fun c hc c' hc' => cIdentity_77 b' hc hc'
    refine h1.subset ?_
    rintro c ⟨b', hb', h⟩
    exact Set.mem_biUnion hb' h
  have := hB.char
  have : Infinite L := CharZero.infinite L
  obtain ⟨T, hT, hc⟩ := hfin.infinite_compl.exists_subset_card_eq J
  refine ⟨T, hc, fun c hcTImpl b hb => (hs b).resolve_right ?_⟩
  rintro ⟨b', hb', e⟩
  exact hT hcTImpl ⟨b', hb', by rwa [← e _ (subIff_3 c)]⟩



def idealMvPolynomial_11 (t : Ω) (T : Finset L) : Ω := ∏ c ∈ T, (t - algebraMap L Ω c)

theorem valueNeZero_530 (hB : ElimInrCondition L t) (T : Finset L) : idealMvPolynomial_11 t T ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun c _ => sub_ne_zero.2 fun h => hB.trans ?_
  rw [h]
  exact isAlgebraic_algebraMap c

theorem algebraMapIdentity_537 (b : FieldPointAbsoluteValueStrictData L t) (T : Finset L) (h : b.1 (idealMvPolynomial_11 t T) < 1) : ∃ c ∈ T,
    b.1 (t - algebraMap L Ω c) < 1 ∧ b.1 (idealMvPolynomial_11 t T) = b.1 (t - algebraMap L Ω c) ∧ b.1 t ≤ 1 := by
  obtain ⟨c, hc, hlt⟩ : ∃ c ∈ T, b.1 (t - algebraMap L Ω c) < 1 := by
    by_contra hn
    push Not at hn
    refine absurd h (not_lt.2 ?_)
    rw [idealMvPolynomial_11, map_prod]
    exact Finset.one_le_prod hn
  refine ⟨c, hc, hlt, ?_, ?_⟩
  · rw [idealMvPolynomial_11, map_prod, ← Finset.mul_prod_erase T _ hc, Finset.prod_eq_one, mul_one]
    intro c' hc'
    have hNeInProof : c ≠ c' := (Finset.ne_of_mem_erase hc').symm
    have e : t - algebraMap L Ω c' = (t - algebraMap L Ω c) + algebraMap L Ω (c - c') := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_right, b.algebraMapEqOne (sub_ne_zero.2 hNeInProof)]
    rwa [b.algebraMapEqOne (sub_ne_zero.2 hNeInProof)]
  · have e := b.1.map_add (t - algebraMap L Ω c) (algebraMap L Ω c)
    rw [sub_add_cancel] at e
    exact e.trans (max_le hlt.le (b.algebraMapLeOne_2 c))

theorem distIdentity_55 (b : FieldPointAbsoluteValueStrictData L t) (T : Finset L) :
    logLeNatAbs (b.1 (idealMvPolynomial_11 t T)) - T.card * logLeNatAbs (max 1 (b.1 t)) = if b.1 (idealMvPolynomial_11 t T) < 1 then logLeNatAbs (b.1 (idealMvPolynomial_11 t T)) else 0 := by
  split_ifs with h
  · obtain ⟨c, -, -, -, ht⟩ := algebraMapIdentity_537 b T h
    simp [max_eq_left ht, valueEqZero_15]
  by_cases ht : b.1 t ≤ 1
  · have hle : b.1 (idealMvPolynomial_11 t T) ≤ 1 := by
      rw [idealMvPolynomial_11, map_prod]
      exact Finset.prod_le_one fun c _ => b.1.map_sub_le ht (b.algebraMapLeOne_2 c)
    have e : b.1 (idealMvPolynomial_11 t T) = 1 := le_antisymm hle (not_lt.1 h)
    simp [e, max_eq_left ht, valueEqZero_15]
  · push Not at ht
    have e : b.1 (idealMvPolynomial_11 t T) = b.1 t ^ T.card := by
      rw [idealMvPolynomial_11, map_prod, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun c _ => Valuation.map_sub_eq_of_lt_left _ ?_
      exact lt_of_le_of_lt (b.algebraMapLeOne_2 c) ht
    rw [e, subEqCard_2, max_eq_right ht.le]
    ring



variable {r : ℕ}

theorem matrixGt_79 (k : SchemeBranchSmoothCurveIntegralData) (hB : ElimInrCondition L t) {ν : FieldPointAbsoluteValueStrictData L t → (Fin r → Ω) → ℝ≥0}
    (hν : SubmoduleSpanCondition_2 ν (⊤ : Submodule Ω (Fin r → Ω))) (κ : Fin r → Ω) :
    CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => UnivSupCondition b.1 (ν b) (1 : Matrix (Fin r) (Fin r) Ω) ∧ ∀ i, b.1 (κ i) ≤ 1 := by
  have dl := k.spanRange_3.degree L Ω t hB (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)
  have hspImpl : Submodule.span Ω (Set.range (1 : Matrix (Fin r) (Fin r) Ω)) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    rw [← expLeAdd v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hli : LinearIndependent Ω (1 : Matrix (Fin r) (Fin r) Ω) := by
    have e : (1 : Matrix (Fin r) (Fin r) Ω) = ⇑(Pi.basisFun Ω (Fin r)) := by
      ext i j
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [e]
    exact (Pi.basisFun Ω (Fin r)).linearIndependent
  have h1 := (dl.basis ν r (1 : Matrix (Fin r) (Fin r) Ω) (by rw [hspImpl]; exact hν) hli).2.2.2
  have h2 := oneNeZeroMem (k.meanInProof hB) (Finset.univ.image κ)
  exact hNNInProof ((k.meanInProof hB).both _ _ h1 h2) fun b hb =>
    ⟨hb.1, fun i => (hb.2 (κ i) (Finset.mem_image_of_mem κ (Finset.mem_univ i))).1⟩

theorem sIdentity_4 (hB : ElimInrCondition L t) (π : Ω) (q : ℚ) : ∃ u : Ω, u ^ q.den = π ^ q.num.toNat := by
  have := hB.closed
  exact IsAlgClosed.exists_pow_nat_eq _ q.den_pos

theorem uNeZero_5 {π u : Ω} {q : ℚ} (hπ : π ≠ 0) (hu : u ^ q.den = π ^ q.num.toNat) : u ≠ 0 := by
  rintro rfl
  rw [zero_pow q.den_pos.ne'] at hu
  exact pow_ne_zero _ hπ hu.symm

theorem mulIdentity_1167 {b : Valuation Ω ℝ≥0} {π u : Ω} {q : ℚ} (hq : 0 ≤ q) (hu : u ^ q.den = π ^ q.num.toNat) :
    logLeNatAbs (b u) = q * logLeNatAbs (b π) := by
  have h := congrArg (fun x => logLeNatAbs (b x)) hu
  simp only [map_pow, subEqCard_2] at h
  have hn : ((q.num.toNat : ℕ) : ℝ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)
  rw [hn] at h
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def, div_mul_eq_mul_div, eq_div_iff hd.ne']
  linarith

theorem normLeRange {b : Valuation Ω ℝ≥0} {π u : Ω} {q : ℚ} (hq0Impl : 0 ≤ q) (hq1Impl : q ≤ 1) (hπ : π ≠ 0)
    (hu : u ^ q.den = π ^ q.num.toNat) (h : b π < 1) : b u ≤ 1 ∧ b π ≤ b u := by
  have e := mulIdentity_1167 (b := b) hq0Impl hu
  have hZeroLtIffIdentity_2 : 0 < b π := zero_lt_iff.2 ((Valuation.ne_zero_iff b).2 hπ)
  have pu : 0 < b u := zero_lt_iff.2 ((Valuation.ne_zero_iff b).2 (uNeZero_5 hπ hu))
  have analyticAtInProof : 0 ≤ logLeNatAbs (b π) := by
    rw [← valueEqZero_15]
    exact (iffUnfoldNegLeNegIff_2 one_pos hZeroLtIffIdentity_2).2 h.le
  have hResDistinct : (q : ℝ) ≤ 1 := by exact_mod_cast hq1Impl
  have hConstantCoeffEqZero_2 : (0 : ℝ) ≤ q := by exact_mod_cast hq0Impl
  constructor
  · refine (iffUnfoldNegLeNegIff_2 one_pos pu).1 ?_
    rw [valueEqZero_15, e]
    exact mul_nonneg hConstantCoeffEqZero_2 analyticAtInProof
  · refine (iffUnfoldNegLeNegIff_2 pu hZeroLtIffIdentity_2).1 ?_
    rw [e]
    exact mul_le_of_le_one_left analyticAtInProof hResDistinct

def univSup_9 (ν : FieldPointAbsoluteValueStrictData L t → (Fin r → Ω) → ℝ≥0) (π : Ω) (u : Fin r → Ω) : FieldPointAbsoluteValueStrictData L t → (Fin r → Ω) → ℝ≥0 :=
  fun b v => if b.1 π < 1 then Finset.univ.sup fun i => b.1 (u i * v i) else ν b v

theorem univSupEqUniv {ν : FieldPointAbsoluteValueStrictData L t → (Fin r → Ω) → ℝ≥0} {π : Ω} {u : Fin r → Ω} {b : FieldPointAbsoluteValueStrictData L t} (h : b.1 π < 1)
    (v : Fin r → Ω) : univSup_9 ν π u b v = Finset.univ.sup fun i => b.1 (u i * v i) := by
  simp [univSup_9, h]

theorem univSupIdentity_10 {ν : FieldPointAbsoluteValueStrictData L t → (Fin r → Ω) → ℝ≥0} {π : Ω} {u : Fin r → Ω} {b : FieldPointAbsoluteValueStrictData L t} (h : ¬b.1 π < 1)
    (v : Fin r → Ω) : univSup_9 ν π u b v = ν b v := by
  simp [univSup_9, h]

theorem univGt_17 (b : Valuation Ω ℝ≥0) {u : Fin r → Ω} (hu : ∀ i, u i ≠ 0) :
    UnivSupCondition b (fun v : Fin r → Ω => Finset.univ.sup fun i => b (u i * v i)) (Matrix.diagonal fun i => (u i)⁻¹) := by
  intro a
  have e : ∑ i, a i • (Matrix.diagonal fun i => (u i)⁻¹) i = fun j => a j * (u j)⁻¹ := by
    ext j
    simp [Finset.sum_apply, Matrix.diagonal_apply]
  simp only [e]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [mul_left_comm, mul_inv_cancel₀ (hu i), mul_one]

theorem submoduleEqTop_44 {u : Fin r → Ω} (hu : ∀ i, u i ≠ 0) :
    Submodule.span Ω (Set.range (Matrix.diagonal fun i => (u i)⁻¹)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun v => ?_
  have e : ∑ i, (v i * u i) • (Matrix.diagonal fun i => (u i)⁻¹) i = v := by
    ext j
    simp [Finset.sum_apply, Matrix.diagonal_apply, hu j]
  rw [← e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end RangeBoundTopCondition_4

open RangeBoundTopCondition_4

theorem groundCondition_6 : GroundCondition := by
  intro k prodEqZero hTypeInProof_8 L Ω _ _ _ t hB r ν hν κ ε hκ hε
  have aevalEqZero := k.meanInProof hB
  have hI := aevalEqZero.vInProof
  have hA := aevalEqZero.both
  obtain ⟨s, hs⟩ : ∃ s : Fin r → ℝ, ∀ i, s i = polynomialIdentity_2 (Ω := Ω) ν (1 : Matrix (Fin r) (Fin r) Ω) i :=
    ⟨_, fun _ => rfl⟩
  have hValueNonneg : 0 < ε / (r + 1) := by positivity
  obtain ⟨J, hJImpl⟩ : ∃ J : ℕ, ∀ i, -s i < J := by
    refine ⟨⌈∑ i, |s i|⌉₊ + 1, fun i => ?_⟩
    have h1 : -s i ≤ ∑ j, |s j| := (neg_le_abs (s i)).trans
      (Finset.single_le_sum (f := fun j => |s j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    push_cast
    linarith [Nat.le_ceil (∑ j, |s j|)]
  choose q hq0Impl hq1Impl hMulEqLeCeil_2 hExistsLeastOfBdd using fun i => maxNonneg_9 (s i) (ε / (r + 1)) J hValueNonneg (hJImpl i)
  obtain ⟨T, hIdealIdentity, hT⟩ := existsCardAlgebraMap hB aevalEqZero (matrixGt_79 k hB hν κ) J
  have hValueNeZero : idealMvPolynomial_11 t T ≠ 0 := valueNeZero_530 hB T
  choose u hu using fun i => sIdentity_4 hB (idealMvPolynomial_11 t T) (q i)
  have hu0 : ∀ i, u i ≠ 0 := fun i => uNeZero_5 hValueNeZero (hu i)
  have hmodImpl : ∀ b : FieldPointAbsoluteValueStrictData L t, b.1 (idealMvPolynomial_11 t T) < 1 →
      (UnivSupCondition b.1 (ν b) (1 : Matrix (Fin r) (Fin r) Ω) ∧ ∀ i, b.1 (κ i) ≤ 1) ∧
        ∃ c ∈ T, b.1 (t - algebraMap L Ω c) < 1 ∧ b.1 (idealMvPolynomial_11 t T) = b.1 (t - algebraMap L Ω c) := by
    intro b h
    obtain ⟨c, hc, hlt, he, -⟩ := algebraMapIdentity_537 b T h
    exact ⟨hT c hc b hlt, c, hc, hlt, he⟩
  have hle : univSup_9 ν (idealMvPolynomial_11 t T) u ≤ ν := by
    intro b v
    by_cases h : b.1 (idealMvPolynomial_11 t T) < 1
    · have appendInProof_8 := (hmodImpl b h).1.1 v
      rw [expLeAdd] at appendInProof_8
      rw [univSupEqUniv h, appendInProof_8]
      refine Finset.sup_mono_fun fun i _ => ?_
      rw [map_mul]
      exact mul_le_of_le_one_left (by positivity) (normLeRange (hq0Impl i) (hq1Impl i) hValueNeZero (hu i) h).1
    · rw [univSupIdentity_10 h]
  have gam_3 : SubmoduleSpanCondition_2 (univSup_9 ν (idealMvPolynomial_11 t T) u) (⊤ : Submodule Ω (Fin r → Ω)) := by
    obtain ⟨hl, N, r', e, constantZeroNumberField, hreImpl, hae⟩ := hν
    obtain ⟨N', hNN, hA', -⟩ := aevalEqZero.level N
      (insert (idealMvPolynomial_11 t T) ((Finset.univ.image fun p : Fin r' × Fin r => e p.1 p.2) ∪ Finset.univ.image u))
    have fix : ∀ (γ : Ω ≃ₐ[N'.1] Ω) (x : Ω), x ∈ N'.1 → γ x = x := fun γ x hx => γ.commutes ⟨x, hx⟩
    refine ⟨fun b => ?_, N', r', e, constantZeroNumberField, ?_, ?_⟩
    · by_cases h : b.1 (idealMvPolynomial_11 t T) < 1
      · exact ⟨r, _, submoduleEqTop_44 hu0, (univGt_17 b.1 hu0).congr fun v _ => (univSupEqUniv h v).symm⟩
      · exact (hl b).congr fun v _ => (univSupIdentity_10 h v).symm
    · intro γ b b' algebraMapInProof_147 a
      have hFixIdentity_2 : γ (idealMvPolynomial_11 t T) = idealMvPolynomial_11 t T := fix γ _ (hA' _ (Finset.mem_insert_self _ _))
      have primeInProof : ∀ i, γ (u i) = u i := fun i => fix γ _ (hA' _ (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ i)))))
      have ringHomEqMatrix : ∀ i j, γ (e i j) = e i j := fun i j => fix γ _ (hA' _ (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun p : Fin r' × Fin r => e p.1 p.2)
          (Finset.mem_univ (i, j))))))
      have hb : b'.1 (idealMvPolynomial_11 t T) = b.1 (idealMvPolynomial_11 t T) := by rw [algebraMapInProof_147, hFixIdentity_2]
      by_cases h : b.1 (idealMvPolynomial_11 t T) < 1
      · rw [univSupEqUniv h, univSupEqUniv (hb ▸ h)]
        refine Finset.sup_congr rfl fun i _ => ?_
        have key : γ ((∑ j, a j • e j) i) = (∑ j, γ (a j) • e j) i := by
          simp [Finset.sum_apply, map_sum, map_mul, ringHomEqMatrix]
        rw [algebraMapInProof_147, map_mul, primeInProof, key]
      · rw [univSupIdentity_10 h, univSupIdentity_10 (by rwa [hb])]
        exact hreImpl (finitePlaceLeInfinitePlace hNN γ) b b' algebraMapInProof_147 a
    · obtain ⟨a, ha, hp⟩ := hA _ _ hae (⟨idealMvPolynomial_11 t T, hValueNeZero, fun b hb => hb⟩ : CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => b.1 (idealMvPolynomial_11 t T) = 1)
      refine ⟨a, ha, fun b hb => (hp b hb).1.congr fun v _ => (univSupIdentity_10 ?_ v).symm⟩
      rw [(hp b hb).2]
      exact lt_irrefl 1
  have differentiableOnEqExp : AlgebraMapCondition_13 (univSup_9 ν (idealMvPolynomial_11 t T) u) κ := by
    obtain ⟨Z, hZImpl⟩ := hκ
    refine ⟨Z ∪ T, fun b => ?_⟩
    by_cases h : b.1 (idealMvPolynomial_11 t T) < 1
    · obtain ⟨⟨-, hOneStrictBound_3⟩, c, hc, -, he⟩ := hmodImpl b h
      refine ⟨c, Finset.mem_union_right _ hc, fun v hvImpl => ?_⟩
      rw [univSupEqUniv h, Finset.sup_le_iff] at hvImpl
      rw [dotProduct, Finset.sum_mul]
      refine Valuation.map_sum_le _ fun i _ => ?_
      have h2 := (normLeRange (hq0Impl i) (hq1Impl i) hValueNeZero (hu i) h).2
      have hviImpl := hvImpl i (Finset.mem_univ i)
      rw [map_mul] at hviImpl
      rw [map_mul, map_mul, ← he]
      calc b.1 (κ i) * b.1 (v i) * b.1 (idealMvPolynomial_11 t T) ≤ 1 * b.1 (v i) * b.1 (u i) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hOneStrictBound_3 i) (by positivity)) h2 (by positivity) (by positivity)
        _ = b.1 (u i) * b.1 (v i) := by ring
        _ ≤ 1 := hviImpl
    · obtain ⟨c, hc, hcvImpl⟩ := hZImpl b
      exact ⟨c, Finset.mem_union_left _ hc, fun v hvImpl => hcvImpl v (by rwa [univSupIdentity_10 h] at hvImpl)⟩
  obtain ⟨⟨m, hm⟩, -, hdiag⟩ := hTypeInProof_8 L Ω t hB r ν hν 1 (by simp)
  obtain ⟨-, hsum', hHdiagIdentity⟩ := hTypeInProof_8 L Ω t hB r (univSup_9 ν (idealMvPolynomial_11 t T) u) gam_3 1 (by simp)
  let m₀ : FieldPointAbsoluteValueStrictData L t → Matrix (Fin r) (Fin r) Ω := fun b => if b.1 (idealMvPolynomial_11 t T) < 1 then 1 else m b
  let m₁ : FieldPointAbsoluteValueStrictData L t → Matrix (Fin r) (Fin r) Ω := fun b =>
    if b.1 (idealMvPolynomial_11 t T) < 1 then Matrix.diagonal (fun i => (u i)⁻¹) else m b
  have hT0Impl : ConstVarSaturationData ν 1 m₀ := by
    intro b
    by_cases h : b.1 (idealMvPolynomial_11 t T) < 1
    · simp only [m₀, h, ite_true, Matrix.mul_one]
      exact ⟨fun i j hij => Matrix.one_apply_ne (ne_of_lt hij), (hmodImpl b h).1.1⟩
    · simp only [m₀, h, ite_false]
      exact hm b
  have coefficientNormInProof : ConstVarSaturationData (univSup_9 ν (idealMvPolynomial_11 t T) u) 1 m₁ := by
    intro b
    by_cases h : b.1 (idealMvPolynomial_11 t T) < 1
    · simp only [m₁, h, ite_true, Matrix.mul_one]
      exact ⟨fun i j hij => Matrix.diagonal_apply_ne _ (ne_of_lt hij),
        (univGt_17 b.1 hu0).congr fun v _ => (univSupEqUniv h v).symm⟩
    · simp only [m₁, h, ite_false]
      exact ⟨(hm b).1, (hm b).2.congr fun v _ => (univSupIdentity_10 h v).symm⟩
  have existsCastSubmatrix := prodEqZero.redInProof_3 L Ω t hB
  have hP := aevalEqZero.product (idealMvPolynomial_11 t T) hValueNeZero
  let φ : FieldPointAbsoluteValueStrictData L t → ℝ := fun b => logLeNatAbs (b.1 (idealMvPolynomial_11 t T)) - T.card * logLeNatAbs (max 1 (b.1 t))
  have hasCompactSupportInProof_6 : SubmoduleColIdentityCondition φ := SubmoduleColIdentityCondition.map₂ hA (fun x y => x - T.card * y) (by simp) hP.1 existsCastSubmatrix.1
  have measurableInProof_43 : eNNRealLeBall φ = J := by
    have hs2Impl : SubmoduleColIdentityCondition ((T.card : ℝ) • fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (max 1 (b.1 t))) :=
      SubmoduleColIdentityCondition.map₂ hA (fun x _ => T.card * x) (by simp) existsCastSubmatrix.1 existsCastSubmatrix.1
    have e1 : φ = (fun b => logLeNatAbs (b.1 (idealMvPolynomial_11 t T))) - (T.card : ℝ) • (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (max 1 (b.1 t))) := by
      funext b
      simp [φ]
    rw [e1, hI.intermediateFieldGt hA hP.1 hs2Impl, hI.smul _ _ existsCastSubmatrix.1, hP.2, existsCastSubmatrix.2.1, hIdealIdentity]
    ring
  have hstepImpl : ∀ i, polynomialIdentity_2 (Ω := Ω) (univSup_9 ν (idealMvPolynomial_11 t T) u) (1 : Matrix (Fin r) (Fin r) Ω) i = s i + q i * J := by
    intro i
    obtain ⟨-, hs0, hm0⟩ := hdiag m₀ hT0Impl i
    obtain ⟨-, -, hm1⟩ := hHdiagIdentity m₁ coefficientNormInProof i
    have hqs : SubmoduleColIdentityCondition ((q i : ℝ) • φ) := SubmoduleColIdentityCondition.map₂ hA (fun x _ => q i * x) (by simp) hasCompactSupportInProof_6 hasCompactSupportInProof_6
    have hptImpl : (fun b : FieldPointAbsoluteValueStrictData L t => -logLeNatAbs (b.1 (m₁ b i i))) = (fun b => -logLeNatAbs (b.1 (m₀ b i i))) + (q i : ℝ) • φ := by
      funext b
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, m₀, m₁, φ]
      rw [distIdentity_55 b T]
      by_cases h : b.1 (idealMvPolynomial_11 t T) < 1
      · simp only [h, ite_true, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, map_one, valueEqZero_15, map_inv₀, logInvEq,
          mulIdentity_1167 (b := b.1) (hq0Impl i) (hu i)]
        ring
      · simp only [h, ite_false]
        ring
    rw [← hm1, hptImpl, hI.add _ _ hs0 hqs, hI.smul _ _ hasCompactSupportInProof_6, hm0, measurableInProof_43, hs]
  refine ⟨univSup_9 ν (idealMvPolynomial_11 t T) u, gam_3, hle, differentiableOnEqExp, fun i => ?_, ?_⟩
  · rw [hstepImpl i]
    exact hMulEqLeCeil_2 i
  · rw [← hsum']
    simp only [hstepImpl]
    have hr : (r : ℝ) * (ε / (r + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc ∑ i, (s i + q i * J) ≤ ∑ i, (max 0 (s i) + ε / (r + 1)) :=
          Finset.sum_le_sum fun i _ => hExistsLeastOfBdd i
      _ = ∑ i, max 0 (s i) + r * (ε / (r + 1)) := by
          rw [Finset.sum_add_distrib]
          simp
      _ ≤ ∑ i, max 0 (polynomialIdentity_2 (Ω := Ω) ν (1 : Matrix (Fin r) (Fin r) Ω) i) + ε := by
          simp only [hs]
          linarith

end Arithmetic.Parshin.CanonicalClassInequality
