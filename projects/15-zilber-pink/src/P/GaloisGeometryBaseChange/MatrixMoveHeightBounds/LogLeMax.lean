module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.HeightLog
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.SumMemSupportMonomial
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.SupportMonomialMatrixMatrix
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ResE
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogLeFinrank

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field.ToFENNRealTheory.ToFOneLeTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

namespace ToFToRealMonoTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem supportMonomialIdentity_5 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A × A) (e : ℕ) :
    (BinaryForms.monomialRow x e).map φ = BinaryForms.monomialRow (φ x.1, φ x.2) e := by
  ext i j
  simp [BinaryForms.monomialRow, map_mul, map_pow]

theorem relBound_62 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (A B : M.Sub ι) : RealValuedLattice.rel (A.map t) (B.map t) ≤ RealValuedLattice.rel A B := by
  rw [← FiniteMassSubmoduleSystem.relIdentity_4, ← FiniteMassSubmoduleSystem.relIdentity_4]
  exact ENNReal.toReal_mono (FiniteMassSubmoduleSystem.relDistinct _ _) (MeasuredSubmoduleSystem.relBound_5 _ t A B)

theorem eIdentity_11 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (p : valuationSubringInProof L) {E₁ E₂ : BinaryForms.Data (h.A.res p.1.P).M k}
    (h₁ : E.ResCondition p E₁) (h₂ : E.ResCondition p E₂) : E₁ = E₂ := by
  rcases E₁ with ⟨g, dt, ap, z, R, it⟩
  rcases E₂ with ⟨g', hApplyIteIdentity, ap', z', R', it'⟩
  obtain ⟨hg1, hz1Impl, hR1⟩ := h₁
  obtain ⟨hg2, hz2, hR2Impl⟩ := h₂
  have e1 : g = g' := funext fun v => (hg1 v).trans (hg2 v).symm
  have e2 : z = z' := funext fun v => (hz1Impl v).trans (hz2 v).symm
  have e3Impl : R = R' := hR1.trans hR2Impl.symm
  subst e1 e2 e3Impl
  rfl

theorem subNonneg_3 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (q : valuationSubringInProof L) (E' : BinaryForms.Data (h.A.res q.1.P).M k) (hE : E.ResCondition q E')
    (e : ℕ) : 0 ≤ FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e) := by
  have h1 := FiniteMassSubmoduleSystem.strictMono_rank.monotone (h.resBound E q E' hE e)
  rw [(h.res q).finrankBoundPolynomialIdentity] at h1
  linarith

theorem resBound_3 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (p : 𝓞 L × 𝓞 L) (q : valuationSubringInProof L) (e : ℕ) :
    ((h.res q).red (E.saturatedHullFamily e e)).map (BinaryForms.monomialRow (q.1.ι p.1, q.1.ι p.2) e) ≤
      (h.res q).red ((E.saturatedHullFamily e e).map (BinaryForms.monomialRow ((p.1 : L), (p.2 : L)) e)) := by
  have logHeightLeFinrank : toF (BinaryForms.monomialRow p e) = BinaryForms.monomialRow ((p.1 : L), (p.2 : L)) e := supportMonomialIdentity_5 _ p e
  have hMvPolynomialIdentity_3 : (BinaryForms.monomialRow p e).map q.1.ι = BinaryForms.monomialRow (q.1.ι p.1, q.1.ι p.2) e := supportMonomialIdentity_5 _ p e
  rw [← logHeightLeFinrank, ← hMvPolynomialIdentity_3]
  exact (h.res q).polynomialIdentityBound _ _

theorem supportMonomialNonneg {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (p : 𝓞 L × 𝓞 L) (q : valuationSubringInProof L) (e : ℕ) :
    0 ≤ FiniteMassSubmoduleSystem.rank ((E.saturatedHullFamily e e).map (BinaryForms.monomialRow ((p.1 : L), (p.2 : L)) e)) -
      FiniteMassSubmoduleSystem.rank (M := (h.A.res q.1.P).M) (((h.res q).red (E.saturatedHullFamily e e)).map (BinaryForms.monomialRow (q.1.ι p.1, q.1.ι p.2) e)) := by
  have h1 := FiniteMassSubmoduleSystem.strictMono_rank.monotone (resBound_3 h E p q e)
  rw [(h.res q).finrankBoundPolynomialIdentity] at h1
  linarith

theorem rankBound {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (p : 𝓞 L × 𝓞 L) (hp : p ≠ 0) (q : valuationSubringInProof L)
    (E' : BinaryForms.Data (h.A.res q.1.P).M k) (hE : E.ResCondition q E') (hq : (q.1.ι p.1, q.1.ι p.2) ≠ 0) (e : ℕ) :
    RealValuedLattice.rankDistance ((h.res q).red ((E.saturatedHullFamily e e).map (BinaryForms.monomialRow ((p.1 : L), (p.2 : L)) e)))
        ((E'.saturatedHullFamily e e).map (BinaryForms.monomialRow (q.1.ι p.1, q.1.ι p.2) e)) ≤
      2 * ((FiniteMassSubmoduleSystem.rank ((E.saturatedHullFamily e e).map (BinaryForms.monomialRow ((p.1 : L), (p.2 : L)) e)) -
        FiniteMassSubmoduleSystem.rank (M := (h.A.res q.1.P).M) (((h.res q).red (E.saturatedHullFamily e e)).map (BinaryForms.monomialRow (q.1.ι p.1, q.1.ι p.2) e))) +
        RealValuedLattice.rel ((h.res q).red (E.saturatedHullFamily e e)) (E'.saturatedHullFamily e e)) +
      (FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e)) := by
  have hxa := resBound_3 h E p q e
  set a := (h.res q).red ((E.saturatedHullFamily e e).map (BinaryForms.monomialRow ((p.1 : L), (p.2 : L)) e)) with ha
  set b := (E'.saturatedHullFamily e e).map (BinaryForms.monomialRow (q.1.ι p.1, q.1.ι p.2) e) with hb
  set x := ((h.res q).red (E.saturatedHullFamily e e)).map (BinaryForms.monomialRow (q.1.ι p.1, q.1.ι p.2) e) with hx
  have hla : FiniteMassSubmoduleSystem.rank (M := (h.A.res q.1.P).M) a =
      FiniteMassSubmoduleSystem.rank ((E.saturatedHullFamily e e).map (BinaryForms.monomialRow ((p.1 : L), (p.2 : L)) e)) := (h.res q).finrankBoundPolynomialIdentity _
  have hp' : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have h1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have h2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    have h1Impl : p.1 = 0 := by exact_mod_cast h1
    have h2' : p.2 = 0 := by exact_mod_cast h2
    exact Prod.ext h1Impl h2'
  have hLMemI : FiniteMassSubmoduleSystem.rank ((E.saturatedHullFamily e e).map (BinaryForms.monomialRow ((p.1 : L), (p.2 : L)) e)) = E.matrixZMod e := by
    rw [← E.isSaturatedIdentity e hp', BinaryForms.SaturatedFamily.tendstoNhdsUniqueEq _ hp', E.isSaturatedEqMatrixZMod]
  have hMatrixZModIdentity_2 : FiniteMassSubmoduleSystem.rank b = E'.matrixZMod e := by
    rw [hb, ← E'.isSaturatedIdentity e hq, BinaryForms.SaturatedFamily.tendstoNhdsUniqueEq _ hq, E'.isSaturatedEqMatrixZMod]
  have hRelEqRelBound : RealValuedLattice.rel a b ≤ RealValuedLattice.rel a x + RealValuedLattice.rel x b := RealValuedLattice.relBound_2 _ _ _
  have hax : RealValuedLattice.rel a x = FiniteMassSubmoduleSystem.rank a - FiniteMassSubmoduleSystem.rank x := by
    rw [RealValuedLattice.relEqSub_2, sup_eq_left.2 hxa, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq]
  have hxb : RealValuedLattice.rel x b ≤ RealValuedLattice.rel ((h.res q).red (E.saturatedHullFamily e e)) (E'.saturatedHullFamily e e) :=
    relBound_62 _ _ _
  have hd : RealValuedLattice.rankDistance a b = 2 * RealValuedLattice.rel a b + (FiniteMassSubmoduleSystem.rank b - FiniteMassSubmoduleSystem.rank a) := by
    have hvImpl := RealValuedLattice.subEqRel a b
    rw [FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq] at hvImpl
    rw [RealValuedLattice.relIdentity_2]
    linarith
  have hg1 := subNonneg_3 h E q E' hE (e - 1)
  have hInrIdentity_3 : E'.matrixZMod e - E.matrixZMod e ≤ FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e) := by
    unfold BinaryForms.Data.matrixZMod
    linarith
  rw [hd]
  linarith

end ToFToRealMonoTheory

namespace ToFToRealMonoTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem heightLeMax {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (c : ℝ) :
    2 * (E.sumR : ℝ) * (∑ v, h.heightImpl (E.z v) + c * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR)) ≤
      heightLog h (2 + 2 * max c 0) E 1 := by
  have hS := heightNonneg_2 h E
  have hΛ := logNonneg_26 h E
  have hm : 0 ≤ max c 0 := le_max_right _ _
  have hcmImpl : c ≤ max c 0 := le_max_left _ _
  have hr : (0 : ℝ) ≤ E.sumR := Nat.cast_nonneg _
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  rw [heightLogEqAdd]
  unfold mLeLog
  simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
  set S := ∑ v, h.heightImpl (E.z v)
  set r : ℝ := (E.sumR : ℝ)
  set Λ := Real.log (2 * E.H * (r + 1))
  rcases eq_or_lt_of_le hr with h0 | hpos
  · have hR : 0 ≤ (2 + 2 * max c 0) * (r + 1) * (S + (r + 1) ^ 2 * Λ) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (add_nonneg hS (mul_nonneg (sq_nonneg _) hΛ))
    have hL : 2 * r * (S + c * r ^ 2 * Real.log (2 * E.H * r)) = 0 := by rw [← h0]; ring
    rw [hL]
    exact hR
  · have h1 : (1 : ℝ) ≤ r := by
      have h3 : (1 : ℕ) ≤ E.sumR := by
        rcases Nat.eq_zero_or_pos E.sumR with h' | h'
        · exfalso
          have h4 : r = 0 := by simp only [r, h', Nat.cast_zero]
          linarith
        · exact h'
      have h2 : ((1 : ℕ) : ℝ) ≤ (E.sumR : ℝ) := Nat.cast_le.2 h3
      simpa [r] using h2
    have hAlgebraMapNeZero : 0 ≤ Real.log (2 * E.H * r) := Real.log_nonneg (by nlinarith)
    have hl : Real.log (2 * E.H * r) ≤ Λ := Real.log_le_log (by positivity) (by nlinarith)
    have hA : c * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * ((r + 1) ^ 2 * Λ) := by
      have e1 : c * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * r ^ 2 * Real.log (2 * E.H * r) := by
        have : 0 ≤ r ^ 2 * Real.log (2 * E.H * r) := mul_nonneg (sq_nonneg _) hAlgebraMapNeZero
        nlinarith
      have e2 : r ^ 2 * Real.log (2 * E.H * r) ≤ (r + 1) ^ 2 * Λ := by
        have : r ^ 2 ≤ (r + 1) ^ 2 := by nlinarith
        exact mul_le_mul this hl hAlgebraMapNeZero (by positivity)
      have e3Impl : max c 0 * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * ((r + 1) ^ 2 * Λ) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left e2 hm
      linarith
    have hB : S + c * r ^ 2 * Real.log (2 * E.H * r) ≤ (1 + max c 0) * (S + (r + 1) ^ 2 * Λ) := by
      have : 0 ≤ (r + 1) ^ 2 * Λ := mul_nonneg (sq_nonneg _) hΛ
      nlinarith
    have hB0 : 0 ≤ (1 + max c 0) * (S + (r + 1) ^ 2 * Λ) :=
      mul_nonneg (by linarith) (add_nonneg hS (mul_nonneg (sq_nonneg _) hΛ))
    calc 2 * r * (S + c * r ^ 2 * Real.log (2 * E.H * r))
        ≤ 2 * r * ((1 + max c 0) * (S + (r + 1) ^ 2 * Λ)) := by
          apply mul_le_mul_of_nonneg_left hB; positivity
      _ ≤ 2 * (r + 1) * ((1 + max c 0) * (S + (r + 1) ^ 2 * Λ)) := by nlinarith
      _ = (2 + 2 * max c 0) * (r + 1) * (S + (r + 1) ^ 2 * Λ) := by ring

end ToFToRealMonoTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

open ToFToRealMonoTheory in
theorem logLeMax : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∃ ε : ℕ → valuationSubringInProof L → ℝ, ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.sumR → (∀ q, 0 ≤ ε e q) ∧
      (∀ s : Finset (valuationSubringInProof L), ∑ q ∈ s, ε e q * h.logCard q ≤ heightLog h c E Hp) ∧
      ∀ (q : valuationSubringInProof L) (E' : BinaryForms.Data (h.A.res q.1.P).M k), E.ResCondition q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        RealValuedLattice.rankDistance ((h.res q).red ((E.saturatedHullFamily e e).map (BinaryForms.monomialRow ((p.1 : L), (p.2 : L)) e)))
          ((E'.saturatedHullFamily e e).map (BinaryForms.monomialRow (q.1.ι p.1, q.1.ι p.2) e)) ≤ ε e q := by
  classical
  obtain ⟨c1, hc1, H1⟩ := sumMemSupportMonomial h
  obtain ⟨c2, hc2Impl, H2⟩ := valuationSubringBound_2 h
  obtain ⟨c3Impl, H3Impl⟩ := SumFiberwiseOfMapsToLogRpowTheory.logLeFinrank_4 h
  have hc3 : 0 ≤ 2 + 2 * max c3Impl 0 := by have := le_max_right c3Impl 0; linarith
  refine ⟨2 * c1 + 2 * c2 + (2 + 2 * max c3Impl 0), by positivity, ?_⟩
  intro k E p Hp hp hHp hp1 hp2
  let ev : ℕ → valuationSubringInProof L → ℝ := fun e q =>
    FiniteMassSubmoduleSystem.rank ((E.saturatedHullFamily e e).map (BinaryForms.monomialRow ((p.1 : L), (p.2 : L)) e)) -
      FiniteMassSubmoduleSystem.rank (M := (h.A.res q.1.P).M) (((h.res q).red (E.saturatedHullFamily e e)).map (BinaryForms.monomialRow (q.1.ι p.1, q.1.ι p.2) e))
  let G : ℕ → valuationSubringInProof L → ℝ := fun e =>
    if he : 1 ≤ e ∧ e ≤ 2 * E.sumR then Classical.choose (H2 E e he.1 he.2) else fun _ => 0
  let X : valuationSubringInProof L → ℝ := fun q =>
    if hx : ∃ E' : BinaryForms.Data (h.A.res q.1.P).M k, E.ResCondition q E' then
      ∑ e ∈ Finset.Icc 1 (2 * E.sumR), (FiniteMassSubmoduleSystem.rank (hx.choose.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e)) else 0
  have hClosedBallMembership : ∀ q, 0 ≤ X q := fun q => by
    simp only [X]
    split_ifs with hx
    · exact Finset.sum_nonneg fun e _ => subNonneg_3 h E q _ hx.choose_spec e
    · exact le_rfl
  have hLogCardIdentity : ∀ s : Finset (valuationSubringInProof L), ∑ q ∈ s, X q * h.logCard q ≤ heightLog h (2 + 2 * max c3Impl 0) E 1 := fun s => by
    have hs : ∑ q ∈ s, X q * h.logCard q =
        ∑ q ∈ s.filter (fun q => ∃ E' : BinaryForms.Data (h.A.res q.1.P).M k, E.ResCondition q E'), X q * h.logCard q := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with hx
      · rfl
      · simp [X, hx]
    rw [hs]
    refine (H3Impl E _ X fun q hq => ?_).trans (heightLeMax h E c3Impl)
    have hx := (Finset.mem_filter.1 hq).2
    exact ⟨hx.choose, hx.choose_spec, by simp only [X, dif_pos hx]⟩
  refine ⟨fun e q => 2 * (ev e q + G e q) + X q, ?_⟩
  intro e he1 he2Impl
  have hG : G e = Classical.choose (H2 E e he1 he2Impl) := by simp only [G, dif_pos (And.intro he1 he2Impl)]
  have hMvPolynomialEqZero := Classical.choose_spec (H2 E e he1 he2Impl)
  rw [← hG] at hMvPolynomialEqZero
  obtain ⟨hG0Impl, hRangeEqBy_4, hDetEqBy⟩ := hMvPolynomialEqZero
  refine ⟨fun q => ?_, fun s => ?_, fun q E' hE hq => ?_⟩
  · have := supportMonomialNonneg h E p q e
    have := hG0Impl q
    have := hClosedBallMembership q
    simp only [ev] at *
    linarith
  · have h1 := H1 E p Hp hp hHp hp1 hp2 e he1 he2Impl s
    have h2 := hRangeEqBy_4 s
    have h3 := hLogCardIdentity s
    have hb1 := heightLogBound h hc2Impl E hHp
    have coeffInProof_53 := heightLogBound h hc3 E hHp
    have hsplit : ∑ q ∈ s, (2 * (ev e q + G e q) + X q) * h.logCard q =
        2 * ∑ q ∈ s, ev e q * h.logCard q + 2 * ∑ q ∈ s, G e q * h.logCard q + ∑ q ∈ s, X q * h.logCard q := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]
    have hSumMemPowerset : heightLog h (2 * c1 + 2 * c2 + (2 + 2 * max c3Impl 0)) E Hp =
        2 * heightLog h c1 E Hp + 2 * heightLog h c2 E Hp + heightLog h (2 + 2 * max c3Impl 0) E Hp := by
      simp only [heightLogEqAdd]; ring
    rw [hSumMemPowerset]
    simp only [ev] at h1 ⊢
    linarith
  · have hd := rankBound h E p hp q E' hE hq e
    have hrel := hDetEqBy q E' hE
    have hMvPolynomialIdentity_19 : FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e) ≤ X q := by
      have hx : ∃ E'' : BinaryForms.Data (h.A.res q.1.P).M k, E.ResCondition q E'' := ⟨E', hE⟩
      have hu : hx.choose = E' := eIdentity_11 h E q hx.choose_spec hE
      simp only [X, dif_pos hx, hu]
      exact Finset.single_le_sum (f := fun e => FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e))
        (fun e _ => subNonneg_3 h E q E' hE e) (Finset.mem_Icc.2 ⟨he1, he2Impl⟩)
    simp only [ev]
    linarith

end ZeroFreeHalfPlane.Field.ToFENNRealTheory.ToFOneLeTheory
