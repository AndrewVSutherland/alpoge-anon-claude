import P.BombieriLangHeights.GeneralTypeModels.EtaleCoordinates

noncomputable section

namespace Arithmetic.SearchHeights

open NumberField Module Height V.SchemeSetting

namespace ArithmeticSearchHeightsCondition_5

theorem logNonneg_6 (F : Type) [Field F] [NumberField F] : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

theorem logHeightCons_4 {F : Type} [Field F] [NumberField F] {N : ℕ} (y : Fin N → F) (t : F) {b : Fin N}
    (hb : y b ≠ 0) : logHeight y ≤ logHeight (Fin.cons 1 (Fin.cons t ((y b)⁻¹ • y)) : Fin (N + 1 + 1) → F) := by
  rw [← logHeight_smul_eq_logHeight y (inv_ne_zero hb)]
  have e : (y b)⁻¹ • y = (Fin.cons 1 (Fin.cons t ((y b)⁻¹ • y)) : Fin (N + 1 + 1) → F) ∘ fun j => j.succ.succ := by
    funext j
    simp
  rw [e]
  exact logHeight_comp_le _ _

end ArithmeticSearchHeightsCondition_5

open ArithmeticSearchHeightsCondition_5 in
theorem searchProcedureGetD : ArithmeticSearchHeightsCondition_5 := by
  intro _ liminfInProof hDL hAddOrderOfEqN hS logMax_19 hPG
  obtain ⟨E, hE, hEtaleCoordinates_2⟩ := etaleCoordinates_9 hDL hAddOrderOfEqN
  obtain ⟨c, hc, P, hP, hPs⟩ := hS
  let Q : ((ℕ × SearchProcedure × List SearchProcedure × List SearchProcedure) × ℕ) × (List ℕ × ℕ) → Prop := fun q =>
    ∀ b < q.1.1.1, P ((q.1.1.1 + 1, E (q.1.1, b)), q.2.1.getD b 0) ∧ c (q.2.1.getD b 0) q.1.2 ≤ q.2.2
  have hgd : Computable fun r : (((ℕ × SearchProcedure × List SearchProcedure × List SearchProcedure) × ℕ) × (List ℕ × ℕ)) × ℕ =>
      r.1.2.1.getD r.2 0 :=
    (Primrec.list_getD 0).to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd
  have hargImpl : Computable fun r : (((ℕ × SearchProcedure × List SearchProcedure × List SearchProcedure) × ℕ) × (List ℕ × ℕ)) × ℕ =>
      ((r.1.1.1.1 + 1, E (r.1.1.1, r.2)), r.1.2.1.getD r.2 0) :=
    ((Computable.succ.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))).pair
      (hE.comp ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair Computable.snd))).pair hgd
  have hQ : REPred Q :=
    liminfInProof.rEPredComputable (P := fun r : (((ℕ × SearchProcedure × List SearchProcedure × List SearchProcedure) × ℕ) × (List ℕ × ℕ)) × ℕ =>
      P ((r.1.1.1.1 + 1, E (r.1.1.1, r.2)), r.1.2.1.getD r.2 0) ∧ c (r.1.2.1.getD r.2 0) r.1.1.2 ≤ r.1.2.2)
      (n := fun q => q.1.1.1) (liminfInProof.and (liminfInProof.comp hP hargImpl) (ComputablePred.to_re (computablePredGt_12
        (hc.comp hgd (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        (Computable.snd.comp (Computable.snd.comp Computable.fst)))))
      (Computable.fst.comp (Computable.fst.comp Computable.fst))
  obtain ⟨g, hg, hgQImpl⟩ := liminfInProof.choice hQ
  refine ⟨fun a => (g a).map Prod.snd, hg.map (Computable.snd.comp Computable.snd), ?_⟩
  intro N w G H θ hw hθ hG hH hyp d
  have hgen : ∀ b < N, ∃ s, P ((N + 1, E ((N, w, G, H), b)), s) := fun b hb =>
    (hPs (N + 1) (E ((N, w, G, H), b))).2 fun x hx =>
      polynomialIdentityHx logMax_19 hPG hDL hAddOrderOfEqN hw hθ hG hH hyp hb ((hEtaleCoordinates_2 _ x).mpr hx)
  choose s hs using fun b : Fin N => hgen b b.2
  have hex : Q (((N, w, G, H), d), (List.ofFn s, ∑ b : Fin N, c (s b) d)) := by
    intro b hb
    dsimp only
    have e : (List.ofFn s).getD b 0 = s ⟨b, hb⟩ := by simp [List.getD_eq_getElem?_getD, hb]
    rw [e]
    exact ⟨hs ⟨b, hb⟩, Finset.single_le_sum (f := fun b => c (s b) d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)⟩
  have hdom : (g ((N, w, G, H), d)).Dom := (hgQImpl _).2 ⟨_, hex⟩
  have hp := Part.get_mem hdom
  set p := (g ((N, w, G, H), d)).get hdom
  have hQp := (hgQImpl _).1 p hp
  refine ⟨p.2, Part.mem_map Prod.snd hp, ?_⟩
  intro F _ _ t hd ht y hy
  obtain ⟨hPowEqAeval, fractionInProof⟩ := hy
  by_cases hy0 : y = 0
  · rw [hy0, logHeight_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (logNonneg_6 F)
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra h
    push Not at h
    exact hy0 (funext h)
  obtain ⟨hPb, hcb⟩ := hQp b b.2
  obtain ⟨σ, hσ⟩ := injectiveEqTrace (F := F) (t := t) (θ := θ) hw (by rw [polynomialIdentity_19]; exact ht) (by rw [polynomialIdentity_19]; exact hθ)
  set y' : Fin (N + 1) → F := Fin.cons t ((y b)⁻¹ • y) with hy'
  set zc : Fin N → ℂ := (σ (y b))⁻¹ • (σ ∘ y) with hzcImpl
  let x : ℕ → ℂ := fun i => if h : i < N + 1 then σ (y' ⟨i, h⟩) else 0
  have hx0 : x 0 = σ t := by simp [x, y']
  have hxs : ∀ j : Fin N, x (j + 1) = zc j := fun j => by
    have hj : (j : ℕ) + 1 < N + 1 := by omega
    simp only [x, hj, ↓reduceDIte]
    show σ (y' j.succ) = _
    simp [y', zc, map_inv₀]
  have htrImpl : trunc N x = mvPolynomialEqAeval θ zc := by
    rw [truncEqAdd, hx0, hσ]
    congr 1
    funext j
    exact hxs j
  have hmapImpl : ∀ e : SearchProcedure, e.val (mvPolynomialEqAeval θ (σ ∘ y)) = σ (e.val (mvPolynomialEqAeval t y)) := fun e => by
    rw [unfoldSearchProcedureGt]
    congr 1
    funext i
    rw [Function.comp_apply, succAddIdentityEq_2 _ (map_zero σ), hσ]
  have hMapZeroDistinct : σ (y b) ≠ 0 := (map_ne_zero σ).mpr hb
  have hAlgebraMapNeMapZero_2 : σ ∘ y = σ (y b) • zc := by
    funext j
    simp only [hzcImpl, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hMapZeroDistinct, one_mul]
  have hzG : zc ∈ zerosOf θ N G := hG _ _ fun e he => by
    show e.val (mvPolynomialEqAeval θ (σ ∘ y)) = 0
    rw [hmapImpl, show e.val (mvPolynomialEqAeval t y) = 0 from hPowEqAeval e he, map_zero]
  have hHsizeIdentity_2 : ∃ e ∈ H, e.val (mvPolynomialEqAeval θ zc) ≠ 0 := by
    by_contra h
    push Not at h
    have h' := hH (σ (y b)) zc h
    rw [← hAlgebraMapNeMapZero_2] at h'
    exact fractionInProof fun e he => (map_eq_zero σ).mp ((hmapImpl e).symm.trans (h' e he))
  have hx : EtaleCoordinates ((N, w, G, H), b) x := by
    show (w.val fun _ => x 0) = 0 ∧ (∀ e ∈ G, e.val (trunc N x) = 0) ∧ (∃ e ∈ H, e.val (trunc N x) ≠ 0) ∧
      x (b + 1) = 1
    rw [htrImpl, hx0, hσ, hxs b]
    exact ⟨hθ, hzG, hHsizeIdentity_2, by simp [zc, hMapZeroDistinct]⟩
  have hlowImpl := (hPs (N + 1) (E ((N, w, G, H), b))).1 _ hPb x ((hEtaleCoordinates_2 _ x).mp hx) F σ y'
    fun j => by simp only [x, j.2, ↓reduceDIte, Fin.eta]
  rw [hd] at hlowImpl
  calc logHeight y ≤ logHeight (Fin.cons 1 y' : Fin (N + 1 + 1) → F) := logHeightCons_4 y t hb
    _ ≤ _ := hlowImpl
    _ ≤ p.2 * (1 + Real.log |(discr F : ℝ)|) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcb) (logNonneg_6 F)

end Arithmetic.SearchHeights
