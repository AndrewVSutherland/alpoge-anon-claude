import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.ValuationIntegrality.ComputableExtend
set_option autoImplicit false

noncomputable section
namespace UniformPoints.RelCutTheory.W
open MvPolynomial IntermediateField Set UniformPoints.MulLeMulValueGroupTheory
open UniformBounds (ht)
open ValuationHeightToolkit (valueGroupInProof)
open UniformPoints.W (Bd E)
theorem succMono {b c : ℕ → ℕ} {p q s a : ℕ} (cbImpl : ∀ s, b s ≤ E p s) (cc : ∀ s, c s ≤ E q s) (e : a = s + s + (s + 2) * s ^ s) :
    Bd 7 (q + (p + (1 + 1 + 1 + 1)) + 1 + 1) s ((a + 1) * c (b a) + 1) := by
  have h : Bd 7 (0 + 1 + 1 + 1) s a := e ▸ Bd.add (Bd.add Bd.subInProof_2 Bd.subInProof_2) (Bd.mul (Bd.succImpl Bd.subInProof_2) (Bd.pow Bd.subInProof_2 Bd.subInProof_2))
  exact Bd.succImpl (Bd.mul (Bd.mono (Bd.succImpl h) (by omega)) (Bd.eNNRealIdentity (cc _) (Bd.eNNRealIdentity (cbImpl _) (Bd.mono h (by omega)))))
theorem trdegEqCardinal (adjoinMembership_2 : UniformPoints.W.MvPolynomialCardCondition_6) (con : UniformPoints.W.UniformBoundsGeneralPosition) (mvPolynomialMemP : UniformPoints.CardAlgebraicIndependentCondition) (uniformPoints_7 : UniformPoints.MvPolynomialTotalDegreeCondition_11) (powIffCast : UniformPoints.MvPolynomialMatrixCondition_6) (lie : UniformPoints.RangeIsTranscendenceBasisCondition) (valuationBound_15 : UniformPoints.ValuationSubringMvPolynomial_2) (uniformPoints_18 : UniformPoints.MvPolynomialCoeffCondition_3) : UniformPoints.W.IsAlgClosedRangeCondition := by
  obtain ⟨c₁, k₁, adjoinMembership_2⟩ := adjoinMembership_2
  obtain ⟨c₂, k₂, con⟩ := con
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, ∀ s, f s = s + s + (s + 2) * s ^ s := ⟨_, fun _ => rfl⟩
  refine ⟨fun s => (f s + 1) * c₂ (c₁ (f s)) + 1, fun s => Bd.mono (succMono k₁ k₂ (hf s)) (by norm_num), ?_⟩
  intro s k K _ _ _ _ fg σ _ _ ac un M hM x x1 top rel U hU
  obtain ⟨n, hn, y, algebraicIndependentElim, spanUniv_3, hh, int⟩ := mvPolynomialMemP k K (Fin M) x
  have tb := valuationEqOne_4 algebraicIndependentElim top int
  rw [Fintype.card_fin] at hn
  rcases isEmpty_or_nonempty (Fin n) with em | ne
  · refine ⟨0, Fin.last _, Fin.last_pos, 0, fun J => ⟨1, one_ne_zero, fun O b p => ?_⟩⟩
    obtain ⟨-, -, u, i, d, -⟩ := p
    exact ((d.1.isEmpty_iff_isAlgebraic.2 (tb.isEmpty_iff_isAlgebraic.1 em)).false i).elim
  have s0 : 0 < s := (Fin.pos_iff_nonempty.2 ne).trans_le (hn.trans hM)
  have fr := (finrankBound_12 tb top spanUniv_3 hn rel).trans (Nat.pow_le_pow_right s0 hM)
  obtain ⟨μ, hμ⟩ : ∃ μ : (Fin s → Fin M) × Fin s → MvPolynomial (Fin s) K, μ = fun j => C (∏ a, x (j.1 a)) * X j.2 := ⟨_, rfl⟩
  obtain ⟨N, argInProof_2, hN⟩ := uniformPoints_7 k K fg (Fin n) ac ne (Fin s) y tb _ μ s fun j => by
    rw [hμ]
    refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]), fun O o => genIdentityBound fun α => (valuationBound_76 _ _ _).trans ?_⟩
    rw [map_prod, ← hh O o]
    exact (Finset.prod_le_pow_card _ _ _ fun a _ => UniformBounds.heightBound x O _).trans_eq (by simp)
  replace argInProof_2 : N.totalDegree ≤ f s := argInProof_2.trans ((Nat.mul_le_mul_left _ fr).trans (hf s ▸ Nat.le_add_left _ _))
  have cd : Fintype.card (Fin s) + Fintype.card (Fin n) + Fintype.card ((Fin s → Fin M) × Fin s) ≤ f s := by
    have := Nat.pow_le_pow_left hM s
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, hf]
    nlinarith
  choose m hm X e cut im using adjoinMembership_2 (f s) k _ _ _ N cd argInProof_2
  choose S Sc hS using fun δ => con (c₁ (f s)) k un (m δ) (hm δ) (X δ) (cut δ)
  choose b hb using fun δ => cardOnePoint_2 (Sc δ)
  have algebraicIndependent_60 : AlgebraicIndependent k (algebraMap K (AlgebraicClosure K) ∘ y) :=
    algebraicIndependentElim.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K _).injective
  have key : ∀ i, ∃ p : Fin (f s + 1) × Fin (c₂ (c₁ (f s))), subalgebraInProof_9 k y (∑ l, C (U i l) * MvPolynomial.X l) (∑ j, (b p.1 p.2 ∘ e p.1) j • μ j) ∧
      subalgebraInProof_9 k y (∑ j, (b p.1 p.2 ∘ e p.1) j • μ j) (∑ l, C (U i l) * MvPolynomial.X l) := fun i => by
    obtain ⟨t, iooCarrier⟩ := evalIffAeval (hU i).2
    rw [← hμ] at iooCarrier
    obtain ⟨δ, dg⟩ := (uniformPoints_18 k K fg _ ac ne _ y tb _).2.1 (algebraMapDistinct_4 (hU i).1)
    rw [← iooCarrier] at dg ⊢
    obtain ⟨δ', le, h⟩ := monicEqAlgebraMap algebraicIndependent_60 (hN t) dg
    obtain ⟨z, hz, rfl⟩ := (im δ').ge h
    obtain ⟨z', hz', l⟩ := hS _ z hz
    obtain ⟨r, rfl⟩ := hb _ hz'
    exact ⟨(⟨δ', Nat.lt_succ_of_le (le.trans argInProof_2)⟩, r), integralIdentityIdentity_2 algebraicIndependent_60 hN (im δ').le
      (fun x x' => powIffCast k K fg _ ac ne _ y tb _ _ _ δ' x x') l⟩
  choose p hp using key
  obtain ⟨i, j, ijImpl, e⟩ : ∃ i j, i < j ∧ p i = p j := by
    obtain ⟨i, j, ijImpl, e⟩ := Fintype.exists_ne_map_eq_of_card_lt p (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
    exact ijImpl.lt_or_gt.elim (⟨i, j, ·, e⟩) (⟨j, i, ·, e.symm⟩)
  obtain ⟨g, hg⟩ := (hp j).1.trans (e ▸ (hp i).2)
  refine ⟨i, j, ijImpl, g, fun J => ?_⟩
  obtain ⟨φ, toOverBaseChange, h⟩ := hg J
  refine ⟨φ, toOverBaseChange, fun O b pd => ?_⟩
  have valuationLePow_5 := lie k K fg σ _ _ x y x1 tb hh O b pd
  have := h O valuationLePow_5
  rwa [genIdentityIdentity_2 valuationBound_15, genIdentityIdentity_2 valuationBound_15, polynomialEqMax, polynomialEqMax, ← hh O valuationLePow_5.1] at this
end UniformPoints.RelCutTheory.W
