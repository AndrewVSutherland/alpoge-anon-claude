import P.TranscendenceValuations.AckermannDegreeBounds.UncurryTotalDegree
import P.TranscendenceValuations.UltraproductPlaces.FinSuccEquivLastSnoc
set_option autoImplicit false

namespace SmallPointsDescent.Val
open ValuationHeightToolkit EffectiveElimination UniformBoundedness UniformBoundedness.OverValuationCondition_3
attribute [local irreducible] EffectiveElimination.iteratedTower

theorem expBound_10 (n g : ℕ) : valuationLePow (T 8) n g ≤ T (31 * n) g := by
  induction n generalizing g with
  | zero => exact le_trans (by decide : 1 ≤ 65536) (containsSpecialLinear _ _)
  | succ n ih =>
    have x : ∀ {j}, Le j (T 0 g) g := .subInProof_2 (xBound_2 _ _)
    have a1 : Le 4 (T 0 g) (matrixEqN g) := .add (.mul (.pow x x) x) .ackBound
    have a2 : Le 18 (T 0 g) (n2Impl (T 8) g) := .add (Le.T 8 (j := 8) (.add (.mul x (.pow a1 x)) x)) .ackBound
    have a3 : Le 21 (T 0 g) (toNNRealSubmodule (T 8) g) := .add (.mul (.mul a1.mono a2) a2.mono) .ackBound
    have a : constantCoeffEqAdd (T 8) g ≤ T 28 g := cMFieldProperties 28 0 (.add (Le.T 8 a2) (.add x (.add (.mul a1.mono a2.mono) (.mul a3.mono a3.mono))))
    have b : Le 0 (T (31 * n + 28 + 1) g) _ := .subInProof_2 ((ih _).trans (addBound_16 a))
    have a' : Le 0 (T (31 * n + 28 + 1) g) _ := .subInProof_2 (a.trans (unfoldContainsSpecialLinearLe (by omega) le_rfl))
    exact cMFieldProperties 2 _ (.add (.mul a' b) (.add a' b)) (by omega)

theorem iffAlgCharZero {k L τ : Type} [Field k] [Field L] [Algebra k L] {g : ℕ} {y : τ → L} {a : L} : AdImpl k g y a ↔ MvPolynomialTotalDegreeCondition_5 k g y a := .rfl
theorem xBoundAlg (alg : CharZeroFamCondition) (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] : IsAlgebraicSubringCondition k L (T 8) := by
  refine ⟨xBound_2 8, fun τ κ _ _ g y u P i l o a d => iffAlgCharZero.2 ?_⟩
  refine (alg k L τ κ g y u ⟨i, l, fun l => iffAlgCharZero.1 (a l)⟩).1 (Polynomial.X - Polynomial.C P) (MvPolynomial.aeval u P)
    ((Polynomial.natDegree_X_sub_C_le P).trans o) (fun i => ?_) ((Polynomial.monic_X_sub_C P).map _).ne_zero ?_
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_) <;> split_ifs
    exacts [MvPolynomial.totalDegree_one.trans_le g.zero_le, MvPolynomial.totalDegree_zero.trans_le g.zero_le, d,
      MvPolynomial.totalDegree_zero.trans_le g.zero_le]
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
  exact sub_self _
theorem ackBound {n g B z : ℕ} (b : B ≤ T (31 * n) g) (h : n ≤ g) (o : 0 < n) (l : z ≤ B) : z * B ^ n ≤ T (50 * g) g ∧ B ≤ T (50 * g) g :=
  ⟨cMFieldProperties 3 (31 * n) (.mul (.subInProof_2 (l.trans b)) (.pow (.subInProof_2 b) (.subInProof_2 (h.trans (xBound_2 _ g))))) (by omega), b.trans (unfoldContainsSpecialLinearLe (by omega) le_rfl)⟩
attribute [local irreducible] T valuationLePow
theorem detLog (alg : CharZeroFamCondition) (iioElim : FrameCardCondition) : SmallPointsDescent.IsCompactSpanBoundCondition := fun k L _ _ _ _ _ n D y c g A f => by
  classical
  have valuationSubringInProof_2 : n + 1 + A.card ≤ g := by simpa using f.2.1
  obtain ⟨Z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := valuationBound_15 (xBoundAlg alg k L) (n + 1) y g A c.tb.1 valuationSubringInProof_2 fun a m => f.2.2 ⟨a, m⟩
  choose U u1 primrecGtUnpair wittVector using fun z : Z => iioElim k L n D y c _ z.1 (z2Impl z.1 z.2)
  obtain ⟨b1Impl, b2Impl⟩ := ackBound (expBound_10 (n + 1) g) (by omega) n.succ_pos ((Fintype.card_coe Z).trans_le z1Impl)
  refine ⟨Finset.univ.biUnion U, (Finset.card_biUnion_le_card_mul _ _ _ fun z _ => u1 z).trans b1Impl, fun u m => ?_,
    fun O o ⟨a, a1, a2, a3⟩ => ?_⟩
  · obtain ⟨z, -, m⟩ := Finset.mem_biUnion.1 m
    exact ⟨(primrecGtUnpair z u m).1, fun i => ((primrecGtUnpair z u m).2 i).trans b2Impl⟩
  obtain ⟨z, m, Ω, _, W, e, φ, rfl, w1Impl, w2Impl, submoduleExpSym⟩ := powMemAddSubmonoid O
  obtain ⟨u, m', q⟩ := wittVector ⟨z, m⟩ _ o
  refine ⟨u, Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, m'⟩, fun γ mγ r l s tendstoGtAtTop ms reg => ?_⟩
  obtain ⟨z', t1, t2⟩ := algebraicIndependent k L n D y c γ r l s tendstoGtAtTop reg (W.comap φ) (fun c => (congrArg (· ∈ W) (w1Impl c)).mpr (o c)) fun t => by
    have : ∀ p q : L, q ≠ 0 → W.valuation (φ p) ≤ W.valuation (φ q) := fun p q z =>
      (comapIffValuation_2 W φ p q).1 ((valuationIffComap _ p q).2 ⟨(absurd · z), t ▸ ValuationSubring.mem_top _⟩)
    have p := this a 1 one_ne_zero
    have q := this 1 a a2
    rw [w2Impl a a1, map_one φ, ← map_one e, ← comapIffValuation_2, map_one] at p q
    exact a3 (le_antisymm p q)
  obtain ⟨i, -, t2⟩ := Finset.lt_sup_iff.1 t2
  rw [← map_pow, ← not_le, comapIffValuation_2, w2Impl _ (ms i), not_le] at t2
  replace t2 : (W.comap e).valuation ((γ * ∏ j, z j) ^ r) < (W.comap e).valuation (s i) := not_le.1 fun t => t2.not_ge (((comapIffValuation_2 W e _ _).1 t).trans (by
    simp only [map_pow, map_mul, map_prod, w2Impl γ mγ]
    exact pow_le_pow_left' (mul_le_mul_right (Finset.prod_le_prod' fun j _ => by simpa only [sub_sub_cancel] using submoduleExpSym j _ (t1 j).2) _) _))
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (t2.trans_le (Finset.le_sup (f := fun i => (W.comap e).valuation (s i))
    (Finset.mem_univ i))) (pow_pos ((Valuation.pos_iff _).2 (primrecGtUnpair _ u m').1) r))
  rw [map_pow, ← mul_pow, map_mul, mul_comm, mul_assoc]
  exact pow_le_pow_left' (le_mul_of_one_le_right' q) r

end SmallPointsDescent.Val
