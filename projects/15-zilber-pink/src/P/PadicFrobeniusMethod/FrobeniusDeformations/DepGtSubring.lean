import P.PadicFrobeniusMethod.FrobeniusDeformations.SubalgebraSubtypeCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.FrobeniusMatrices
open Matrix X
open ChevalleyGroups.TwoValMulTheory (supLeMaxBoundMem)

theorem succToRingHom {p : ℕ} {e : Loc p} {b h h'} (s : e.SubalgebraToSubringCondition h h') (N : ℕ) : e.SubalgebraToSubringCondition (e.matrixMvPolynomial_3 b N h) (e.matrixMvPolynomial_3 b N h') := by
  induction N with
  | zero => exact s
  | succ N ih =>
    obtain ⟨k, m, q⟩ := ih
    exact ⟨k.map e.σ, supLeMaxBoundMem e.σ.toRingHom starIdentity (fun a h => (e.toRingHomSubtype ⟨a, h⟩).2) m, by rw [Loc.matrixMvPolynomial_3, Loc.matrixMvPolynomial_3, q, Matrix.map_mul, mul_assoc]⟩
theorem hInProof_2 {p : ℕ} {e : Loc p} {h h' h''} (s : e.SubalgebraToSubringCondition h h') (t : e.SubalgebraToSubringCondition h' h'') : e.SubalgebraToSubringCondition h h'' :=
  let ⟨_, m, q⟩ := s
  let ⟨_, m', q'⟩ := t
  ⟨_, mul_mem m m', by rw [q', q, mul_assoc]⟩
set_option maxHeartbeats 1000000 in
theorem depGtSubring (k : subringInProof_10 submoduleSubmonoidEnd) (psi : RangeAlgebraMapCondition) (mulMemLinearMap : MatrixConditionMonotoneCondition_2) (constantCoeffEqAlgebraMap : UltrafilterDerivationCondition_2) (natIdealIdentity : SubringFinrankIdentityCondition) (selGrp : RelativeInequalityAtSubringCondition) (finrankBound_12 : MatMatrixCondition) (tow : BoxConditionLamCondition) (depGtTwo : MvPolynomialSubringCondition_8) (matrixEqExp : PtsCardCarrierCondition)
    (depGtSubring_2 : MvPolynomialSubalgebraCondition) (selSubmodule : MvPolynomialCondition_13) (selDen : SubringCondition_10) : SubmoduleCondition_22 := fun D 𝒞 g s => by
  obtain ⟨c, c0, u⟩ := selDen D 𝒞 g s
  obtain ⟨c', -, v⟩ := (k.depGt (subringInProof_10.depGt psi ((subInProof_4 mulMemLinearMap).depGt ((subInProof_4 constantCoeffEqAlgebraMap).depGt (subringInProof_10.depGt natIdealIdentity (subringInProof_10.depGt selGrp (subringInProof_10.depGt finrankBound_12 (subringInProof_10.depGt tow (subringInProof_10.depGt depGtTwo
    (subringInProof_10.depGt matrixEqExp (subringInProof_10.depGt depGtSubring_2 selSubmodule))))))))))) D 𝒞 g s
  refine ⟨c + c', by omega, fun p _ e t l => ?_⟩
  obtain ⟨J, ok, ⟨-, ⟨r⟩⟩, ⟨_, constantCoeffEqAlgebraMap⟩, natIdealIdentity, selGrp, finrankBound_12, tow, depGtTwo, matrixEqExp, depGtSubring_2, selSubmodule⟩ := v p e t (by omega)
  have subIsSymm : ∀ {P Q : Pt e}, subringInProof_13 P Q → subringInProof_13 Q P := fun n => (natIdealIdentity.1 _ _ n).1
  have tr : ∀ {P Q T : Pt e}, subringInProof_13 P Q → subringInProof_13 Q T → subringInProof_13 P T := fun n m => (natIdealIdentity.1 _ _ n).2.1 _ (.inl m)
  have smImpl : ∀ {P Q : Pt e} {h b h' b'}, intermediateFieldMatrix P h b → intermediateFieldMatrix Q h' b' → subringInProof_13 P Q → b = b' ∧ e.SubalgebraToSubringCondition h h' := fun a b n =>
    ((natIdealIdentity.2 _ _ _ a).2.2.2.2.1 _ _ _ b).1 n
  have ssImpl : ∀ {h h'}, e.SubalgebraToSubringCondition h h' → e.SubalgebraToSubringCondition h' h := fun ⟨_, m, q⟩ => ⟨_, (J.subalgebraEqTop m).1, by rw [q, mul_assoc, (J.dotProductInProof (dualNumberModel m)).1, mul_one]⟩
  refine ⟨spanRangeIndicatorBase r, fun N P h b h' m x z => ?_, ?_, ?_, ?_, ?_, ?_, fun N P h b h' Q Λ Δ Δ' m y x x' => ?_⟩
  · obtain ⟨k, mk, G', w'⟩ := (constantCoeffEqAlgebraMap r ⊤ b).1 h' x
    have f : frameInProof P h b := ⟨1, one_mem _, blockTriangularIff.2 (diagonalInProof_2 (aIdentity e.μ).zero_mem _), (mul_one h).symm ▸ m⟩
    obtain ⟨G, w⟩ := J.existsMkAckBound f
    obtain ⟨k', rfl, -⟩ := (J.subalgebraEqTop mk).2
    obtain ⟨U, U', V, elimSubmodule, -⟩ := (constantCoeffEqAlgebraMap r ⊤ b).2.2 N h _ G G' ((constantCoeffEqAlgebraMap r ⊤ b).2.1 h G w (J.bMemSubalgebra_2 natIdealIdentity f)) w w' fun i j => by
      rw [← mul_assoc, mul_apply, Finset.mul_sum]
      exact sum_mem fun q _ => mul_assoc (_ : e.K) _ _ ▸ mul_mem (z i q) (k' q j).2
    obtain ⟨Q, st⟩ := (tow r ok N ⟨b, h, _, U, U', V, elimSubmodule⟩ P f).1
    obtain ⟨_, -, -, mvPolynomialInProof_5⟩ := id st.2.1
    exact ⟨Q, _, P, Q, (natIdealIdentity.2 _ _ _ m).1, (natIdealIdentity.2 _ _ _ mvPolynomialInProof_5).1, ⟨_, mvPolynomialInProof_5⟩, ⟨_, mk, rfl⟩, st⟩
  · rintro N P h b h' Q m ⟨𝔞, P₁, Q₁, n, n', ⟨h'', mvPolynomialInProof_5⟩, s, ⟨_, -, -, m₁⟩, ⟨k, mk, -, m₂⟩, -⟩
    obtain rfl := (smImpl m m₁ n).1
    exact ⟨h'', mvPolynomialInProof_5, hInProof_2 (succToRingHom s N) (hInProof_2 ⟨k, mk, rfl⟩ (smImpl m₂ mvPolynomialInProof_5 n').2)⟩
  · rintro N P P' h' h'' Q Q' ⟨𝔞, P₁, Q₁, n, n', -, s, st⟩ ⟨𝔟, P₂, Q₂, o, o', -, s', st'⟩ q sl
    have valuationIdentity_7 := tr (tr (subIsSymm n) q) o
    obtain ⟨_, -, -, m₁⟩ := id st.1
    obtain ⟨_, -, -, m₂⟩ := id st'.1
    obtain ⟨k, mk, -, m₃⟩ := id st.2.1
    have evalIdentity := (smImpl m₁ m₂ valuationIdentity_7).1
    obtain ⟨_, G', _, -, w', -⟩ := 𝔟.ok
    rw [← evalIdentity] at w'
    have s₂ := hInProof_2 (hInProof_2 (ssImpl s) sl) s'
    obtain ⟨Q₃, n₃, f₃⟩ := (finrankBound_12 Q₁ _ _).2 _ _ m₃ (hInProof_2 (ssImpl ⟨k, mk, rfl⟩) (succToRingHom s₂ N)) (((finrankBound_12 _ _ _).1 st.1).2.2.2 N _ _ w')
    obtain ⟨𝔠, e1, e2, e3Impl, sc⟩ := matrixEqExp r ok N 𝔞 _ _ P₂ Q₃ 𝔟.h 𝔟.h' G' st valuationIdentity_7 n₃ (evalIdentity ▸ st'.1) w' s₂ f₃
    exact tr ((natIdealIdentity.1 _ _ (tr (subIsSymm n') n₃)).2.1 _ (.inr ((tow r ok N 𝔟 P₂ st'.1).2 _ _ (depGtTwo r ok N 𝔠 𝔟 _ _ (e1.trans evalIdentity) e2 e3Impl sc) st'))) o'
  · rintro N P h' Q η m ⟨𝔞, P₁, Q₁, n, n', ⟨_, mvPolynomialInProof_5⟩, s, st⟩
    exact ⟨𝔞, _, _, (natIdealIdentity.1 _ _ n).2.2.1 η m, (natIdealIdentity.1 _ _ n').2.2.1 η m, ((natIdealIdentity.2 _ _ _ mvPolynomialInProof_5).2.2.1 η m).imp fun _ h => h.1, s,
      (depGtSubring_2 r ok N 𝔞 _ _ st).1 η m⟩
  · rintro N P h' Q g m ⟨𝔞, P₁, Q₁, n, n', ⟨_, mvPolynomialInProof_5⟩, ⟨k, mk, s⟩, st⟩
    obtain ⟨𝔟, e1, e2, constantCoeffEqAdd⟩ := (depGtSubring_2 r ok N 𝔞 _ _ st).2 g m
    exact ⟨𝔟, _, _, (natIdealIdentity.1 _ _ n).2.2.2.1 g, (natIdealIdentity.1 _ _ n').2.2.2.1 g, ⟨_, e1 ▸ (natIdealIdentity.2 _ _ _ mvPolynomialInProof_5).2.2.2.1 g m⟩,
      ⟨k, mk, by rw [e2, s, mul_assoc]⟩, constantCoeffEqAdd⟩
  · rintro N P h' Q P' Q' ⟨𝔞, P₁, Q₁, n, n', ⟨_, mvPolynomialInProof_5⟩, ⟨k, mk, s⟩, st⟩ cp isAdicCompleteIdeal
    have cjImpl := selGrp 1
    simp only [pow_one] at cjImpl
    obtain ⟨_, -, -, -, _, _, a₁, -⟩ := id st.1
    obtain ⟨_, -, -, -, _, _, a₂, -⟩ := id st.2.1
    obtain ⟨P₂, c₁⟩ := (cjImpl P₁).1 _ _ _ a₁
    obtain ⟨Q₂, c₂⟩ := (cjImpl Q₁).1 _ _ _ a₂
    obtain ⟨𝔟, e1, e2, constantCoeffEqAdd⟩ := selSubmodule r N 𝔞 _ _ _ _ st c₁ c₂
    exact ⟨𝔟, P₂, Q₂, (((cjImpl P).2 _ cp).1 _ _ c₁).2.2 n, (((cjImpl Q₁).2 _ c₂).1 _ _ isAdicCompleteIdeal).2.2 n', ⟨_, e1 ▸ ((cjImpl Q).2 _ isAdicCompleteIdeal).2.2.2.2 _ _ mvPolynomialInProof_5⟩,
      ⟨k.map e.σ, supLeMaxBoundMem e.σ.toRingHom starIdentity (fun a h => (e.toRingHomSubtype ⟨a, h⟩).2) mk, by rw [e2, s, Matrix.map_mul]⟩, constantCoeffEqAdd⟩
  obtain ⟨U, U', ev, evalEqZero_5, g, ⟨a1, a2, a3, -, a4Impl⟩, ⟨b1Impl, b2Impl, b3Impl, -, b4Impl⟩, z⟩ := u p e t (by omega) r ok N P h b h' Q Λ Δ Δ' m y x x'
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have q : (0 : ℝ) < c * p ^ (N + 1) := by positivity
  have q' : (c : ℝ) * p ^ (N + 1) ≤ (c + c' : ℕ) * p ^ (N + 1) := by gcongr; omega
  have le := Real.rpow_le_rpow_of_exponent_le p1.le (show -1 / (c * p ^ (N + 1) : ℝ) ≤ -1 / ((c + c' : ℕ) * p ^ (N + 1)) by
    rw [neg_div, neg_div]; exact neg_le_neg (one_div_le_one_div_of_le q q'))
  have lt := Real.rpow_lt_one_of_one_lt_of_neg p1 (div_neg_of_neg_of_pos neg_one_lt_zero (q.trans_le q'))
  exact ⟨U, U', ev, evalEqZero_5, g, ⟨a1, a2, fun i => (a3 i).trans le, lt, a4Impl⟩, ⟨b1Impl, b2Impl, fun i => (b3Impl i).trans le, lt, b4Impl⟩, z⟩

end PureShimura.PadicFrobenius.FrobeniusMatrices
