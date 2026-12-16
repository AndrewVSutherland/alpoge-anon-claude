import P.CanonicalClassInequality.NodeLengthInequality.Points
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

namespace LamFramesCondition_3

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

omit [Algebra L Ω] in
theorem topIdentity_4 {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S) (β : S.endInProof) : M.idealMvPowerSeries (S.topInProof β) = M.idealMvPowerSeries β := by
  ext a
  simp only [EtaleCoordinates.idealMvPowerSeries, EtaleCoordinates.Over, S.hTopIdentity]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem rangeBoundIffOnePoint {S : FintFieldAlgRedData L} (β : S.endInProof) : β ∈ S.rangeBound ↔ S.topInProof β ≠ β := by
  simp [FintFieldAlgRedData.rangeBound]

theorem topMemRangeBound {S : FintFieldAlgRedData L} {β : S.endInProof} (h : β ∈ S.rangeBound) : S.topInProof β ∈ S.rangeBound := by
  rw [rangeBoundIffOnePoint] at h ⊢
  intro e
  rw [S.hTopIdentity] at e
  exact h e.symm

omit [Algebra L Ω] in
theorem qMembership_9 [IrreducibleSubmoduleCondition Ω F] (hC : CardInjectiveSupportMonomialPrimes) {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} {β : S.endInProof} {c : Ω}
    {q : F} (hp : M.par β ∈ M.idealMvPowerSeries β) (hp' : M.par (S.topInProof β) ∈ M.idealMvPowerSeries β)
    (hc : M.par β * M.par (S.topInProof β) = algebraMap Ω F c) (hc0 : c ≠ 0) (hvImpl : M.v β.1 (M.par β) = 1)
    (hv' : M.v (S.topInProof β).1 (M.par (S.topInProof β)) = 1) (h1 : q * M.par β ∈ M.idealMvPowerSeries β)
    (h2 : q * M.par (S.topInProof β) ∈ M.idealMvPowerSeries β) : q ∈ M.idealMvPowerSeries β := by
  have hpq : M.par β * M.par (S.topInProof β) ≠ 0 := by
    rw [hc]
    exact (map_ne_zero _).2 hc0
  have hpne : M.par β ≠ 0 := left_ne_zero_of_mul hpq
  have hParNeRightNeZeroOfMul : M.par (S.topInProof β) ≠ 0 := right_ne_zero_of_mul hpq
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · by_cases hq : q = 0
    · exact Or.inl hq
    have e := hC.unfoldVAdd Ω F x _ _ hpne hParNeRightNeZeroOfMul
    rw [hc, hC.ratFunc Ω F x c hc0] at e
    have a1 := (hp.1 x hx).resolve_left hpne
    have a2 := (hp'.1 x hx).resolve_left hParNeRightNeZeroOfMul
    have e2 := hC.unfoldVAdd Ω F x q (M.par β) hq hpne
    have a3 := (h1.1 x hx).resolve_left (mul_ne_zero hq hpne)
    exact Or.inr (by omega)
  · have h := h1.2.1
    rwa [map_mul, hvImpl, mul_one] at h
  · have h := h2.2.2
    rwa [map_mul, hv', mul_one] at h

theorem addEqMul_52 {K : Type} [Field K] {G G' A A' B B' p p' g l σ : K} (hG : G ≠ 0) (hp : p ≠ 0)
    (hp' : p' ≠ 0) (hg : g ≠ 0) (h1 : σ = G * (A * (p / g) + A' * (p' / -g)))
    (h2 : σ = G' * (B * (p' / -g) + B' * (p / g))) :
    (G' * (B * (p' / -g) * (l + g / (p * p')) + B' * (p / g) * l) -
        G * (A * (p / g) * l + A' * (p' / -g) * (l + g / (p * p')))) / G = (A' - G' / G * B) / p ∧
      (A' - G' / G * B) / p * p = A' - G' / G * B ∧ (A' - G' / G * B) / p * p' = A - G' / G * B' := by
  have e : G * (A * p - A' * p') = G' * (B' * p - B * p') := by
    have h := h1.symm.trans h2
    field_simp at h
    linear_combination h
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination (-(l * p)) * e
  · field_simp
  · field_simp
    linear_combination (-1 : K) * e

def existsSubringClosure {ρ : ℕ} {S : FintFieldAlgRedData L} (X : Frame Ω F) (M : EtaleCoordinates Ω F S) (P : Finset S.endInProof)
    (lam : S.endInProof → Fin ρ → F) (G a a' : S.endInProof → F) (j : Fin ρ) (β : S.endInProof) : F :=
  G β * (a β * (matrixLog M P β / M.gen X β) * lam β j +
    a' β * (matrixLog M P (S.topInProof β) / M.gen X (S.topInProof β)) * lam (S.topInProof β) j)

omit [Algebra L Ω] in
theorem leCiSupSizeLe {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} {G : S.endInProof → F} (hG : TopSizeFinModelData M G) (β : S.endInProof) :
    M.v β.1 (G β) ≤ arithmeticInProof_21 M G β.1 :=
  le_ciSup (f := fun P => M.v β.1 (G ⟨β.1, P⟩))
    ⟨M.v β.1 (G β), by rintro _ ⟨P', rfl⟩; exact (hG.size β.1 P' β.2).le⟩ β.2

end LamFramesCondition_3

open LamFramesCondition_3 in
theorem spanCondition_5 : SpanCondition_9 := by
  intro k prodEqZero L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w₀ io hP hA f lam hF n G hG σ a a' hσ
  have hpre := hP.model.pre
  have hC := k.aevalEqAlgebraMap
  have hAnalyticAtLeMax := k.loc.coord L Ω F t hB E.X b S M hpre
  have setInProof_4 := k.loc.parInProof L Ω F t hB E.X b S M hpre
  have hMvPolynomialEqZero := k.loc.rangeEqTop L Ω F t hB E.X b S M hpre
  have hSp := k.loc.split L Ω F t hB E.X b S M hpre
  have hgen : ∀ β, M.gen E.X β ≠ 0 := fun β h0 => by
    have h := (hMvPolynomialEqZero β).2.1
    simp [EtaleCoordinates.mvPolynomialEqEval_2, h0] at h
  have cardCondition_62 : toAffinePoint_2 M G ∅ :=
    ⟨fun β _ h => by simp at h, fun i hi => by simp at hi, fun i _ => by have := hG.deg i; omega⟩
  have hxx : ∀ β, M.v β.1 (matrixLog M P β) ≤ 1 := fun β => by
    unfold matrixLog
    split_ifs
    · exact (hpre.par β).1.2.1
    · simp
  have hxo : ∀ β, M.v β.1 (matrixLog M P (S.topInProof β)) ≤ 1 := fun β => by
    unfold matrixLog
    split_ifs
    · have h := (hpre.par (S.topInProof β)).1.2.2
      rwa [S.hTopIdentity] at h
    · simp
  have key : ∀ j, ∃ φ : F, ∀ β, (φ - existsSubringClosure E.X M P lam G a a' j β) / G β ∈ M.idealMvPowerSeries β := by
    intro j
    refine prodEqZero.matrixLogMemV L Ω F t hB E.X b S M hpre G ∅ hG.rangeEqTop cardCondition_62 (existsSubringClosure E.X M P lam G a a' j) ?_ ?_ ?_
    ·
      intro β
      obtain ⟨indepInProof_49, hPar_11, hRootDistinct⟩ := hσ β
      obtain ⟨isOpenInProof_33, hTopInProof_55, hOrderEqAdd⟩ := hσ (S.topInProof β)
      rw [S.hTopIdentity] at hOrderEqAdd
      rw [topIdentity_4] at isOpenInProof_33 hTopInProof_55
      obtain ⟨R, hR⟩ := (hSp β).1
      have placeCondition_2 : ∀ z, z ∈ M.idealMvPowerSeries β ↔ z ∈ R := fun z => by rw [← hR]; rfl
      have lamTop := hF.jumpImpl β j
      unfold existsSubringClosure
      rw [S.hTopIdentity]
      by_cases hc : (β ∈ P ∨ S.topInProof β ∈ P) ∧ j = io β
      · rw [ite_eq_left hc] at lamTop
        have hn : β ∈ S.rangeBound := hc.1.elim (fun h => hP.sub h) fun h => by
          have h' := topMemRangeBound (hP.sub h)
          rwa [S.hTopIdentity] at h'
        have hx : matrixLog M P β = M.par β := ite_eq_left hc.1
        have hy : matrixLog M P (S.topInProof β) = M.par (S.topInProof β) := ite_eq_left (by rw [S.hTopIdentity]; exact hc.1.symm)
        obtain ⟨c, hc0, -, hpp⟩ := (hpre.par β).2.2 hn
        have hpq : M.par β * M.par (S.topInProof β) ≠ 0 := by rw [hpp]; exact (map_ne_zero _).2 hc0
        rw [hx, hy, (setInProof_4 β hn).1] at hRootDistinct hOrderEqAdd
        obtain ⟨e1, e2, e3Impl⟩ := addEqMul_52 (l := lam β j) (hG.rangeEqTop.ne β) (left_ne_zero_of_mul hpq)
          (right_ne_zero_of_mul hpq) (hgen β) hRootDistinct hOrderEqAdd
        rw [lamTop, hx, hy, (setInProof_4 β hn).1, e1]
        have hu : G (S.topInProof β) / G β ∈ R := (placeCondition_2 _).1 (hG.rangeEqTop.topInProof β)
        refine qMembership_9 hC (hpre.par β).1 (by rw [← topIdentity_4]; exact (hpre.par (S.topInProof β)).1) hpp hc0
          (hAnalyticAtLeMax β).2.2.1 (hAnalyticAtLeMax (S.topInProof β)).2.2.1 ?_ ?_
        · rw [e2, placeCondition_2]
          exact R.sub_mem ((placeCondition_2 _).1 hPar_11) (R.mul_mem hu ((placeCondition_2 _).1 isOpenInProof_33))
        · rw [e3Impl, placeCondition_2]
          exact R.sub_mem ((placeCondition_2 _).1 indepInProof_49) (R.mul_mem hu ((placeCondition_2 _).1 hTopInProof_55))
      · rw [ite_eq_right hc, add_zero] at lamTop
        rw [lamTop]
        have e : G (S.topInProof β) * (a (S.topInProof β) * (matrixLog M P (S.topInProof β) / M.gen E.X (S.topInProof β)) * lam β j +
            a' (S.topInProof β) * (matrixLog M P β / M.gen E.X β) * lam β j) -
            G β * (a β * (matrixLog M P β / M.gen E.X β) * lam β j +
              a' β * (matrixLog M P (S.topInProof β) / M.gen E.X (S.topInProof β)) * lam β j) = 0 := by
          linear_combination lam β j * hRootDistinct - lam β j * hOrderEqAdd
        rw [e, zero_div, placeCondition_2]
        exact R.zero_mem
    ·
      have second : ∀ β, M.v β.1 (matrixLog M P (S.topInProof β) * ((lam (S.topInProof β) j - f j) / M.gen E.X (S.topInProof β))) ≤ 1 := by
        intro β
        by_cases hn : β ∈ S.rangeBound
        · have lamTop := hF.jumpImpl β j
          rw [(setInProof_4 β hn).1]
          by_cases hc : (β ∈ P ∨ S.topInProof β ∈ P) ∧ j = io β
          · rw [ite_eq_left hc] at lamTop
            have hy : matrixLog M P (S.topInProof β) = M.par (S.topInProof β) := ite_eq_left (by rw [S.hTopIdentity]; exact hc.1.symm)
            obtain ⟨c, hc0, -, hpp⟩ := (hpre.par β).2.2 hn
            have hpq : M.par β * M.par (S.topInProof β) ≠ 0 := by rw [hpp]; exact (map_ne_zero _).2 hc0
            have hp := left_ne_zero_of_mul hpq
            have hp' := right_ne_zero_of_mul hpq
            have hg := hgen β
            have e : matrixLog M P (S.topInProof β) * ((lam (S.topInProof β) j - f j) / -M.gen E.X β) =
                -(matrixLog M P (S.topInProof β) * ((lam β j - f j) / M.gen E.X β)) - (M.par β)⁻¹ := by
              rw [lamTop, hy]
              field_simp
              ring
            rw [e]
            refine ((M.v _).map_sub _ _).trans (max_le ?_ ?_)
            · rw [Valuation.map_neg, map_mul]
              exact mul_le_one' (hxo β) (hF.isOpenMemTarget β j)
            · rw [map_inv₀, (hAnalyticAtLeMax β).2.2.1, inv_one]
          · rw [ite_eq_right hc, add_zero] at lamTop
            rw [lamTop, div_neg, mul_neg, Valuation.map_neg, map_mul]
            exact mul_le_one' (hxo β) (hF.isOpenMemTarget β j)
        · have ho : S.topInProof β = β := by
            by_contra h
            exact hn ((rangeBoundIffOnePoint β).2 h)
          have h := hxo β
          rw [ho] at h ⊢
          rw [map_mul]
          exact mul_le_one' h (hF.isOpenMemTarget β j)
      have hb : ∀ β, M.v β.1 (existsSubringClosure E.X M P lam G a a' j β - σ * f j) ≤ arithmeticInProof_21 M G β.1 := by
        intro β
        obtain ⟨indepInProof_49, hPar_11, hRootDistinct⟩ := hσ β
        have e : existsSubringClosure E.X M P lam G a a' j β - σ * f j = G β * (a β * matrixLog M P β *
            ((lam β j - f j) / M.gen E.X β) + a' β * (matrixLog M P (S.topInProof β) *
              ((lam (S.topInProof β) j - f j) / M.gen E.X (S.topInProof β)))) := by
          rw [hRootDistinct]
          unfold existsSubringClosure
          ring
        rw [e, map_mul]
        refine mul_le_of_le_of_le_one (leCiSupSizeLe hG.rangeEqTop β) (((M.v _).map_add _ _).trans (max_le ?_ ?_))
        · rw [map_mul, map_mul]
          exact mul_le_one' (mul_le_one' indepInProof_49.2.1 (hxx β)) (hF.isOpenMemTarget β j)
        · rw [map_mul]
          exact mul_le_one' hPar_11.2.1 (second β)
      intro i P₁ P₂
      have e : existsSubringClosure E.X M P lam G a a' j ⟨i, P₁⟩ - existsSubringClosure E.X M P lam G a a' j ⟨i, P₂⟩ =
          (existsSubringClosure E.X M P lam G a a' j ⟨i, P₁⟩ - σ * f j) -
            (existsSubringClosure E.X M P lam G a a' j ⟨i, P₂⟩ - σ * f j) := by ring
      rw [e]
      exact ((M.v i).map_sub _ _).trans (max_le (hb ⟨i, P₁⟩) (hb ⟨i, P₂⟩))
    ·
      have hfin : ({x : PlaceImpl Ω F | x.valuationIdentity (G (M.sp x)) ≠ 0} ∪
          ({x | E.X.K x ≠ 0} ∪ {x | ¬x.oneLeFinrank 0 (E.h j)})).Finite := by
        refine hG.rangeEqTop.fin.union (E.X.K.hasFiniteSupport.union ?_)
        by_cases h0 : E.h j = 0
        · exact Set.finite_empty.subset fun x hx => hx (Or.inl h0)
        · exact (hC.ratFunc_4 Ω F _ h0).subset fun x hx hx0 => hx (Or.inr (by omega))
      refine hfin.subset fun x hx => ?_
      by_contra hUnivGtGood
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hUnivGtGood
      obtain ⟨hG0Impl, hK0, listHeightLog⟩ := hUnivGtGood
      apply hx
      have hov : M.Over x (M.sp x) := Or.inl rfl
      have hOverEqInr : M.Over x (S.topInProof (M.sp x)) := Or.inr (S.hTopIdentity _).symm
      have toR : ∀ {z : F} {β'}, z ∈ M.idealMvPowerSeries β' → M.Over x β' → z ∈ x.R :=
        fun hz h => (hC.placeCondition_2 Ω F x _).2 (hz.1 x h)
      have hValuationIdentity_127 : ∀ {z : F}, x.valuationIdentity z = 0 → z⁻¹ ∈ x.R := fun {z} hz => by
        by_cases h0 : z = 0
        · rw [h0, inv_zero]
          exact x.R.zero_mem
        · refine (hC.placeCondition_2 Ω F x _).2 (Or.inr ?_)
          rw [x.orderIdentity hC.unfoldVAdd h0, hz]
          rfl
      have emptyInProof_10 : G (M.sp x) ∈ x.R := (hC.placeCondition_2 Ω F x _).2 (Or.inr hG0Impl.ge)
      have hHMemR : E.prodMemF x.R j ∈ x.R := by
        unfold Ext.prodMemF
        split_ifs
        · exact x.R.zero_mem
        · exact (hC.placeCondition_2 Ω F x _).2 listHeightLog
      have hMatrixLogIdentity : ∀ β', M.Over x β' → matrixLog M P β' ∈ x.R := fun β' h => by
        unfold matrixLog
        split_ifs
        · exact toR (hpre.par β').1 h
        · exact x.R.one_mem
      have hLamIdentity_12 : ∀ β', M.Over x β' → lam β' j / M.gen E.X β' ∈ x.R := fun β' h => by
        have e : lam β' j / M.gen E.X β' = E.prodMemF x.R j * (M.gen E.X β')⁻¹ -
            (E.prodMemF x.R j - lam β' j) / M.gen E.X β' := by ring
        rw [e]
        exact sub_mem (mul_mem hHMemR (hValuationIdentity_127 (by rw [(hMvPolynomialEqZero β').1 x h]; exact hK0)))
          ((hC.placeCondition_2 Ω F x _).2 (hF.reg β' x h j))
      have e : existsSubringClosure E.X M P lam G a a' j (M.sp x) = G (M.sp x) * (a (M.sp x) * matrixLog M P (M.sp x) *
          (lam (M.sp x) j / M.gen E.X (M.sp x)) + a' (M.sp x) * matrixLog M P (S.topInProof (M.sp x)) *
            (lam (S.topInProof (M.sp x)) j / M.gen E.X (S.topInProof (M.sp x)))) := by
        unfold existsSubringClosure
        ring
      rw [e]
      exact (hC.placeCondition_2 Ω F x _).1 (mul_mem emptyInProof_10 (add_mem
        (mul_mem (mul_mem (toR (hσ _).1 hov) (hMatrixLogIdentity _ hov)) (hLamIdentity_12 _ hov))
        (mul_mem (mul_mem (toR (hσ _).2.1 hov) (hMatrixLogIdentity _ hOverEqInr)) (hLamIdentity_12 _ hOverEqInr))))
  choose φ hφ using key
  refine ⟨φ, fun β => ⟨fun j => (φ j - existsSubringClosure E.X M P lam G a a' j β) / G β, fun j => hφ j β, ?_⟩⟩
  have hAevalEqBy_2 := hG.rangeEqTop.ne β
  refine Prod.ext (funext fun j => ?_) ?_
  · simp only [inrLeValuation, existsSubringClosure, Prod.smul_mk, Prod.fst_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Prod.smul_fst]
    field_simp
    ring
  · simp only [inrLeValuation, Prod.smul_mk, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [(hσ β).2.2]
    ring

end Arithmetic.Parshin.CanonicalClassInequality
