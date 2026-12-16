import P.TranscendenceValuations.DescentDegreeBounds.ExistsNumberFieldSpecialises
import P.TranscendenceValuations.DescentDegreeBounds.DPosBind

set_option autoImplicit false
namespace SmallPointsDescent.LeOfAddLeLeftIffOfFalseTheory
open MvPolynomial ValuationHeightToolkit FunctionFieldHeights Matrix UniformBoundedness EffectiveElimination EffectiveElimination.C.SumAlgEquivSumAssocTheory Arithmetic.V.EffectiveForm NumberField Sum
open Fintype (card)
noncomputable section
attribute [local irreducible] EffectiveElimination.iteratedTower

theorem finsuppLeN (g : ℕ) : T 170 (T (50 * T 8 g) (T 8 g)) ≤ W g := (addBound_16 le_rfl).trans ((addBound_131 _ _).trans (monotoneNatOfLeSuccAddBoundLe (by
  have a := idealLeValuationBound (containsSpecialLinear 8 g)
  have b := Nat.mul_le_mul_right (T 8 g) (show 65536 ≤ T 8 g from containsSpecialLinear 8 g)
  have c : 65536 ≤ T 8 g := containsSpecialLinear 8 g
  exact le_trans (by omega) (a.trans_eq (addEqPow 8 _).symm)) 1))
theorem vEqZero (al : CharZeroFamCondition) (subringInProof_18 : CharZeroFamCondition_2) (lo : IsCompactSpanBoundCondition) {L κ Λ I : Type} [Field L] [IsAlgClosed L] [CharZero L] [Fintype κ] [Fintype I] {n g : ℕ}
    {D} {w : κ → L} {S : Fin (n + 1) → κ} (lam : Λ → ℚ) (a : I → L) (c : DerivationIsTranscendenceBasisDual ℚ D (w ∘ S)) (h : B.FamImpl g (w ∘ S) w) (k : card I ≤ g + g)
    (t : ∀ i, MvPolynomialTotalDegreeCondition_5 ℚ (T 8 g) (w ∘ S) (a i)) : ∃ (U Λ' : Type) (_ : Fintype U) (_ : Fintype Λ') (mu : Λ' → ℚ)
      (u : Option U → Fin (n + 1) → MvPolynomial (Fin (n + 1) ⊕ Λ ⊕ Λ') ℤ) (j : Option U → L),
      card (Option U) + card Λ' ≤ T 6 (T (50 * T 8 g) (T 8 g)) ∧ (∀ β i, Bounded (T 6 (T (50 * T 8 g) (T 8 g))) (u β i)) ∧
      (∀ i, u none i = X (inl i)) ∧ (∀ β, j β ≠ 0 ∧ j β = ev (w ∘ S) (fun l => ((Sum.elim lam mu l : ℚ) : L))
        (of fun a i => pderiv (inl a) (u β i)).det / ev (w ∘ S) (fun l => ((Sum.elim lam mu l : ℚ) : L)) (∏ i, u β i)) ∧
      ∀ (γ : I) (e l : ℕ) (s : Fin l → I), 0 < e → a γ ≠ 0 → CoeffEvalCondition D (a γ) e (valueGroupInProof · fun k => a (s k)) → ∃ k₀, ∀ O, Over ℚ O →
        (∀ β k, j β ^ e * a (s k) / a γ ^ e ∈ O) → O.valuation (j none ^ e * a (s k₀) / a γ ^ e) = 1 ∧ ∀ i, O.valuation (w (S i)) = 1 := by
  classical
  have n1 : n + 1 ≤ g := (Fintype.card_fin _).ge.trans (le_of_add_le_left h.2.1)
  have y0Impl : ∀ i, w (S i) ≠ 0 := fun i => h.1.ne_zero i
  have a0 : ∀ j, Le j (T 0 g) g := fun j => Le.subInProof_2 (xBound_2 0 g)
  have subgroupInProof_2 : g + g + (g + g) ≤ T 8 g := cMFieldProperties 2 0 (((a0 0).add (a0 0)).add ((a0 0).add (a0 0)))
  have ty : ∀ i, MvPolynomialTotalDegreeCondition_5 ℚ (T 8 g) (w ∘ S) (w (S i)) := fun i => by
    simpa only [evalIdentity_93, map_one, div_one] using lamGt_7 al h (by omega) lam (boundedDegree_14 (by omega) (boundedDegreeMvPolynomial_9 (inl (S i)))) (boundedDegree_14 g.zero_le boundedDegreeMvPolynomial_10) (by simp)
  obtain ⟨U, u1, primrecGtUnpair, wittVector⟩ := lo ℚ L n D _ c (T 8 g) (Finset.univ.image (Sum.elim a (w ∘ S))) ⟨h.1, by
    have := Finset.card_image_le (s := Finset.univ) (f := Sum.elim a (w ∘ S))
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
    rw [Fintype.card_fin, Fintype.card_coe]; omega, fun b => by
      obtain ⟨_ | _, -, e⟩ := Finset.mem_image.1 b.2
      exacts [(congrArg (MvPolynomialTotalDegreeCondition_5 ℚ _ _) e).mp (t _), (congrArg (MvPolynomialTotalDegreeCondition_5 ℚ _ _) e).mp (ty _)]⟩
  have valuationLtOne : g ≤ T (50 * T 8 g) (T 8 g) := (xBound_2 8 g).trans (xBound_2 _ _)
  generalize T (50 * T 8 g) (T 8 g) = d at u1 primrecGtUnpair valuationLtOne ⊢
  choose m hm using fun (u : U) i => aevalIdentity_97 ((primrecGtUnpair u u.2).2 i) (w ∘ S)
  have d0 : ∀ j, Le j (T 0 d) (d + 1) := fun j => Le.subInProof_2 ((Nat.add_le_add_left (show 1 ≤ 65536 by norm_num) d).trans (xBound 0 _))
  have d1 : ∀ j, Le j (T 0 d) (n + 1) := fun j => (d0 j).lamInProof_2 (by omega)
  have d2 : ∀ j, Le j (T 0 d) (U.card + 1) := fun j => (d0 j).lamInProof_2 (by omega)
  have elimBound_2 : aevalInProof_3 D (w ∘ S) = (∏ i, w (S i))⁻¹ := by
    rw [← Finset.prod_inv_distrib, ← det_diagonal]
    exact congrArg det (Matrix.ext fun a i => by rw [of_apply, c.dual, diagonal_apply]; split_ifs with e <;> simp [e])
  have mulIdentity_28 : ∀ {Λ : Type} (lam : Λ → ℚ) (u : Fin (n + 1) → MvPolynomial (Fin (n + 1) ⊕ Λ) ℤ) v,
      (∀ i, ev (w ∘ S) (fun l => (lam l : L)) (u i) = v i) → aevalInProof_3 D v = ev (w ∘ S) (fun l => (lam l : L))
        (of fun a i => pderiv (inl a) (u i)).det / ev (w ∘ S) (fun l => (lam l : L)) (∏ i, u i) := fun lam u v e => by
    rw [← detIdentity_22, ← _root_.funext e]
    exact congrArg det (Matrix.ext fun a i => congrArg (· / _) (aevalEqPolynomial (D a) (c.dual a) lam _))
  refine ⟨U, U × Fin (n + 1) × (Fin (n + 1) → Fin (d + 1)), inferInstance, inferInstance, fun i => m i.1 i.2.1 i.2.2,
    fun β i => β.elim (X (inl i)) fun u => valuationLtIsAlgebraic (fun μ => X (inr (inr (u, i, μ)))) fun l => X (inl l),
    fun β => β.elim (aevalInProof_3 D (w ∘ S)) fun u => aevalInProof_3 D fun i => aeval (w ∘ S) (u.1 i), ?_, ?_, fun _ => rfl, ?_, fun γ e l s e0 z r => ?_⟩
  · simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ]
    exact cMFieldProperties 5 0 ((d2 _).add (((d2 _).lamInProof_2 (Nat.le_succ _)).mul ((d1 _).mul ((d0 0).pow (d1 0)))))
  · rintro (_ | u) i <;> simp only [Option.elim, valuationLtIsAlgebraic]
    · exact boundedDegree_14 (le_trans (by norm_num) (containsSpecialLinear 6 d)) (boundedDegreeMvPolynomial_9 _)
    refine boundedDegree_14 ?_ (boundedDegreeCard_2 fun μ => boundedDegree_19 (boundedDegreeMvPolynomial_9 _) (boundedDegreeCard_2 fun l => boundedDegree_14 ((mul_one _).trans_le (μ l).2.le) (boundedDegree_20 (boundedDegreeMvPolynomial_9 _) _)).2).1
    simp only [Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    exact cMFieldProperties 3 0 ((Le.add Le.ackBound ((d1 0).mul (d0 0))).add ((d0 0).pow (d1 0)))
  · rintro (_ | u) <;> simp only [Option.elim]
    · exact ⟨elimBound_2.trans_ne (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => y0Impl i)), mulIdentity_28 _ _ _ (evalIdentity_93 _ _)⟩
    exact ⟨(primrecGtUnpair u u.2).1, mulIdentity_28 _ _ _ fun i => (aevalIdentityCharZeroGt _ _ _).trans (by simp only [evalIdentity_93, evalIdentity_42]; exact hm u i)⟩
  have un : ∀ O, Over ℚ O → (∀ (u : U) k, (aevalInProof_3 D fun i => aeval (w ∘ S) (u.1 i)) ^ e * a (s k) / a γ ^ e ∈ O) →
      ∀ i, Sum.elim a (w ∘ S) i ≠ 0 → O.valuation (Sum.elim a (w ∘ S) i) = 1 := fun O o p i q => by_contra fun v => by
    have f := fun i => Finset.mem_image_of_mem (Sum.elim a (w ∘ S)) (Finset.mem_univ i)
    obtain ⟨u, b, x⟩ := wittVector O o ⟨_, f i, q, v⟩
    have J := pow_pos (zero_lt_iff.2 ((map_ne_zero O.valuation).2 (primrecGtUnpair u b).1)) e
    refine (x _ (f (inl γ)) e l _ e0 (fun k => f (inl (s k))) r).not_ge ((le_div_iff₀' J).1 (Finset.sup_le fun k _ =>
      (le_div_iff₀' J).2 ?_))
    have := (O.valuation_le_one_iff _).2 (p ⟨u, b⟩ k)
    rwa [map_div₀, map_mul, map_pow, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero O.valuation).2 z)) e)] at this
  obtain ⟨k₀, mvPolynomialInProof⟩ : ∃ k, a (s k) ≠ 0 := by_contra fun q => by
    obtain ⟨Q, -, p⟩ := subringInProof_18 ℚ L _ _ (T 8 g) _ (w ∘ S) ⟨h.1, by rw [Fintype.card_fin]; omega, ty⟩ {0} fun O o _ =>
      ⟨0, Finset.mem_singleton_self _, un O o (fun u k => by
        rw [not_not.1 (not_exists.1 q k), mul_zero, zero_div]; exact zero_mem _) (inr 0) (y0Impl 0)⟩
    simpa using congrArg constantCoeff (h.1 (show aeval (w ∘ S) (X 0 * Q 0) = aeval (w ∘ S) (1 : MvPolynomial _ ℚ) by simpa using p))
  refine ⟨k₀, fun O o p => ?_⟩
  have v := un O o fun u => p (some u)
  have y : ∀ i, O.valuation (w (S i)) = 1 := fun i => v (inr i) (y0Impl i)
  exact ⟨by simp [elimBound_2, map_prod, y, show O.valuation (a γ) = 1 from v (inl γ) z, show O.valuation (a (s k₀)) = 1 from v (inl _) mvPolynomialInProof], y⟩

end
end SmallPointsDescent.LeOfAddLeLeftIffOfFalseTheory
