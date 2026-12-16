import P.DiophantineApplications.WronskianRatioBounds.NormedFieldDerivationCondition
import P.DiophantineApplications.WronskianRatioBounds.MvPolynomialHaveI3

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem hfHg : binaryPolynomialBinaryPolynomial_4.SupportMonomialCondition := by
  intro K F _ _ _ D B T C Θ A P R hR h1 h2 h3
  choose θ a b using h2
  refine ⟨θ C.root, fun x => h1 x _ _ (a x) ?_⟩
  induction C.conn x with
  | refl => exact hR.refl _
  | @tail y z _ s ih =>
    obtain ⟨d, d', s⟩ := s
    exact hR.trans (hR.symm (h3 _ _ _ _ s (b y d) (b z d'))) ih

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F
theorem oneBound_323 (S : DualNumberInProof 2 K F D) (hN : InfDetFinDimData K S.finsuppStrictBound) (d : S.Dir) {c : K} (h : ‖c‖ ≤ 1) : S.w d (ι c) ≤ 1 := by
  rw [eqOrNeNeZeroIffEq S d (S.const d c)]; simpa using (hN c 1).2 (by simpa using h)
theorem normLtOne_7 (S : DualNumberInProof 2 K F D) (hN : InfDetFinDimData K S.finsuppStrictBound) (d : S.Dir) {c : K} (h : S.w d (ι c) < 1) : ‖c‖ < 1 := by
  rw [eqOrNeNeZeroIffEq S d (S.const d c)] at h
  exact lt_of_not_ge fun z => h.not_ge (by simpa using (hN 1 c).2 (by simpa using z))
variable {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) {e e' : Σ x, (C.S x).Dir}
theorem iffEdgeMapDiv (he : C.Edge e e') {x y : F} (hy : y ≠ 0) (h : ∀ δ, x / y ∈ T δ) :
    (C.S e.1).w e.2 x ≤ (C.S e.1).w e.2 y ↔ (C.S e'.1).w e'.2 x ≤ (C.S e'.1).w e'.2 y := by
  obtain ⟨_, -, b⟩ := (C.edge _ _ he).2
  have := (b _ (h _)).2.2
  rwa [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)),
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))] at this
theorem subLtOne_2 (hl : EdgeAlgebraMapCondition C) (he : C.Edge e e') {g : F} (h : ∀ δ, g ∈ T δ) {c c' : K}
    (hc : (C.S e.1).w e.2 (ι c) ≤ 1) (h1 : (C.S e.1).w e.2 (g - ι c) < 1) (h2 : (C.S e'.1).w e'.2 (g - ι c') < 1) :
    (C.S e'.1).w e'.2 (ι c - ι c') < 1 := by
  have b := Valuation.map_add_le _ h1.le hc
  rw [sub_add_cancel] at b
  have := Valuation.map_sub_lt _ h2 (hl e e' he g (h _) c b h1)
  rwa [sub_sub_sub_cancel_left] at this

theorem mvPolynomialMax : binaryPolynomialBinaryPolynomial_4.NormedFieldDerivationCondition_2 := by
  intro K F _ _ _ D B T C b mvPolynomialInProof c c' e e' ne hl hN hg hq hc _ he s s'
  have pick : ∀ p q, ∃ i, (i = p ∨ i = q) ∧ (C.S e.1).w e.2 (b i) = max ((C.S e.1).w e.2 (b p)) ((C.S e.1).w e.2 (b q)) ∧
      (C.S e'.1).w e'.2 (b i) = max ((C.S e'.1).w e'.2 (b p)) ((C.S e'.1).w e'.2 (b q)) := fun p q => by
    rcases le_total ((C.S e.1).w e.2 (b p)) ((C.S e.1).w e.2 (b q)) with h | h
    · exact ⟨q, Or.inr rfl, (max_eq_right h).symm, (max_eq_right ((iffEdgeMapDiv C he (ne q) fun δ => hq δ p q).1 h)).symm⟩
    · exact ⟨p, Or.inl rfl, (max_eq_left h).symm, (max_eq_left ((iffEdgeMapDiv C he (ne p) fun δ => hq δ q p).1 h)).symm⟩
  obtain ⟨i, i0, i1Impl, i2Impl⟩ := pick 0 1
  obtain ⟨j, j0Impl, j1Impl, j2Impl⟩ := pick 2 3
  refine normLtOne_7 _ (hN _) e'.2 ?_
  rw [map_sub]
  exact subLtOne_2 C hl he (fun δ => hg δ i j) (oneBound_323 _ (hN _) _ hc) (s i j i0 j0Impl i1Impl j1Impl) (s' i j i0 j0Impl i2Impl j2Impl)

theorem mvPolynomialAlgebraMap_10 : binaryPolynomialBinaryPolynomial_4.NormedFieldDerivationCondition := by
  intro K F _ _ _ D B T C a mvPolynomialInProof polynomialMvPolynomial padicValNatInProof e e' ne hl hN hg hq tendstoGtCoeff _ t3Impl hDLeMax t0 hZeroLtOneDistinct notBallCountable he s s'
  obtain ⟨u, hu⟩ : ∃ u : Fin 4 → F, ∀ i, u i = algebraMap K F (polynomialMvPolynomial i - padicValNatInProof i) := ⟨_, fun _ => rfl⟩
  have wittVector : u 3 = 0 := by rw [hu, t3Impl, hDLeMax, sub_zero, map_zero]
  have u0 : u 0 = u 1 + u 2 := by rw [hu, hu, hu, t0, hZeroLtOneDistinct, ← map_add]; congr 1; ring
  have up : ∀ i, (C.S e'.1).w e'.2 (a i) = maxCoordinateValuation ((C.S e'.1).w e'.2) a →
      (C.S e.1).w e.2 (a i) = maxCoordinateValuation ((C.S e.1).w e.2) a := fun i h => by
    obtain ⟨k, hk⟩ := existsExistsMemEqSupUniv ((C.S e.1).w e.2) a
    exact le_antisymm (leSupMemUnivLe_2 _ _ _)
      (hk.ge.trans ((iffEdgeMapDiv C he (ne i) fun δ => hq δ k i).2 ((leSupMemUnivLe_2 _ _ _).trans h.ge)))
  obtain ⟨m, hm⟩ : ∃ m, ∀ i, i ≠ m → (C.S e'.1).w e'.2 (a i) = maxCoordinateValuation ((C.S e'.1).w e'.2) a := by
    by_cases h : ∃ m, (C.S e'.1).w e'.2 (a m) ≠ maxCoordinateValuation ((C.S e'.1).w e'.2) a
    · obtain ⟨m, h⟩ := h
      refine ⟨m, fun i hi => ?_⟩
      have := notBallCountable (i, m) hi
      rcases max_choice ((C.S e'.1).w e'.2 (a i)) ((C.S e'.1).w e'.2 (a m)) with b | b
      · exact b.symm.trans this
      · exact (h (b.symm.trans this)).elim
    · exact ⟨0, fun i _ => by_contra fun z => h ⟨i, z⟩⟩
  have key : ∀ i j, i ≠ m → j ≠ m → ∀ x, x = u j - u i → (C.S e'.1).w e'.2 x < 1 := fun i j hi hj x hx => by
    have := subLtOne_2 C hl he (fun δ => hg δ i j) (by
      rw [map_sub]; exact Valuation.map_sub_le _ (oneBound_323 _ (hN _) _ (tendstoGtCoeff j)) (oneBound_323 _ (hN _) _ (tendstoGtCoeff i)))
      (s i j (up i (hm i hi)) (up j (hm j hj))) (s' i j (hm i hi) (hm j hj))
    rw [hx, hu, hu]
    convert this using 2
    simp only [map_sub]; ring
  obtain ⟨b1Impl, b2Impl⟩ : (C.S e'.1).w e'.2 (u 1) < 1 ∧ (C.S e'.1).w e'.2 (u 2) < 1 := by
    fin_cases m
    · exact ⟨key 3 1 (by decide) (by decide) _ (by rw [wittVector, sub_zero]), key 3 2 (by decide) (by decide) _ (by rw [wittVector, sub_zero])⟩
    · exact ⟨key 2 0 (by decide) (by decide) _ (by rw [u0]; ring), key 3 2 (by decide) (by decide) _ (by rw [wittVector, sub_zero])⟩
    · exact ⟨key 3 1 (by decide) (by decide) _ (by rw [wittVector, sub_zero]), key 1 0 (by decide) (by decide) _ (by rw [u0]; ring)⟩
    · exact ⟨key 2 0 (by decide) (by decide) _ (by rw [u0]; ring), key 1 0 (by decide) (by decide) _ (by rw [u0]; ring)⟩
  intro i
  refine normLtOne_7 _ (hN _) e'.2 ?_
  rw [← hu]
  fin_cases i
  · exact (congrArg _ u0).trans_lt (Valuation.map_add_lt _ b1Impl b2Impl)
  · exact b1Impl
  · exact b2Impl
  · exact (congrArg _ wittVector).trans_lt (by simp)

end Arithmetic.TwoAdicEighthPowers
