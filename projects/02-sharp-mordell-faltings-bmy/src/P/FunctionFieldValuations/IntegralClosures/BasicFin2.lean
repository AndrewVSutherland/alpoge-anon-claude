import P.FunctionFieldValuations.IntegralClosures.Clear

namespace Arithmetic.FunctionFieldValuations
open AlgebraicFunctionFields.V IsLocalRing IsMaxToLocalSubringMemOfIsMaxOfIsTheory MapOneSubOfLtMemMapIffOfSurjectiveTheory

theorem isAlgClosedSubmodule.withZeroIdentity_10 {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [submoduleInProof_4 K L] (o : valuationSubringInProof K L)
    (A : Finset (valuationSubringInProof K L)) : ∃ x : L, x ≠ 0 ∧ ∀ Q ≠ o, Q.1 x ≤ 1 ∧ (Q ∈ A → Q.1 x < 1) := by
  classical
  set D : Dv K L := Finsupp.single o ((genusImpl K L : ℤ) + A.card) - ∑ Q ∈ A, mvPolynomialEqAeval Q with hD
  have := degreeLeGenus D
  have d : D.degree = genusImpl K L := by simp [hD]
  obtain ⟨x, hx, x0⟩ := yMembership_8 (D := D) (by omega)
  refine ⟨x, x0, fun Q ne => ?_⟩
  have e : D Q = -if Q ∈ A then 1 else 0 := by simp [hD, ne, Finsupp.single_apply]
  have := withZeroIff.1 hx Q
  rw [e] at this
  refine ⟨this.trans ?_, fun a => this.trans_lt ?_⟩
  · rw [← WithZero.exp_zero, WithZero.exp_le_exp]; split_ifs <;> omega
  · rw [← WithZero.exp_zero, WithZero.exp_lt_exp, ite_eq_left a]; omega

theorem basicFin_2 (h : LocalityContractData) : MvPolynomialIsPreconnectedCondition := by
  classical
  intro K L _ _ _ _ _ _ W hW f hf S sub ⟨V₁, h₁⟩ cl
  obtain ⟨_, _, hV, hb, hQ⟩ := h.basic K L W hW
  have fin := (h.closure K L W hW f hf).1.subset (Set.sdiff_subset (t := S))
  have : ∀ V : OrderEmbOfFinCondition L W, ∃ P Q, detLog W f (bijectiveKer W Q) = AnalyticOnNhdSubfieldCondition.detLog ⟨V, P⟩ f := fun V => by
    obtain ⟨_, -⟩ := hV V
    obtain ⟨t, ht, -⟩ := submoduleInProof_4.ex (k := ResidueField W) (F := V.AlgebraicClosureMvPolynomialCarrier)
    obtain ⟨P, -⟩ := existsFinsuppSingle ht
    exact ⟨P, (h.contractInProof_2 K L W hW f hf _ (hb ⟨V, P⟩).1 ((hb ⟨V, P⟩).2 f).1).2.1⟩
  choose P Q e using this
  refine sub.antisymm (Set.sdiff_eq_empty.1 (by_contra fun ne => ?_))
  obtain ⟨x, x0, hx⟩ := isAlgClosedSubmodule.withZeroIdentity_10 (Q V₁) (fin.toFinset.image Q)
  obtain ⟨a, a0, ⟨V, rangeIff_2, ev⟩, ha⟩ := evalIff fin (Set.nonempty_iff_ne_empty.2 ne) x0 fun V => (hV V).2.1 _
  obtain ⟨_, -⟩ := hV V
  have val : ∀ R : valuationSubringInProof K L, R.1 (x / algebraMap K L a) = R.1 x := fun R => by rw [map_div₀, R.2.2 a a0, div_one]
  have off : ∀ p R, detLog W f (bijectiveKer W R) = AnalyticOnNhdSubfieldCondition.detLog ⟨V, p⟩ f → R ≠ Q V₁ := fun p R c d =>
    rangeIff_2.2 (cl ⟨V₁, P V₁⟩ ⟨V, p⟩ h₁ rangeIff_2.1 ((e V₁).symm.trans (d ▸ c)))
  have reg : ∀ p, x / algebraMap K L a ∈ AnalyticOnNhdSubfieldCondition.detLog ⟨V, p⟩ f := fun p =>
    h.locality K L W hW f hf _ (hb ⟨V, p⟩).1 ((hb ⟨V, p⟩).2 f).1 _
      (fun b m c => ha _ ⟨m, fun s => rangeIff_2.2 (cl b ⟨V, p⟩ s rangeIff_2.1 c)⟩) fun R c => val R ▸ (hx R (off p R c)).1
  have z : (Q V).1 (x / algebraMap K L a) < 1 := val _ ▸ (hx _ (off _ _ (e V))).2
    (Finset.mem_image_of_mem _ (fin.mem_toFinset.2 rangeIff_2))
  have l := (((valuationStrictBound_7 (hQ (Q V)).1 (hb ⟨V, P V⟩).1).1 (e V)) _ ((e V).ge (reg _))).2
    (((hQ (Q V)).2 _).2.2.2 ⟨z.le, by rw [((Q V).valuationIff_7 z.le).2 z, map_zero]; exact zero_lt_one⟩)
  obtain ⟨p, hp⟩ := existsFinsuppSingle (transcendentalInProof_5 (P V) (V.polynomialIdentityIffValuation_2.2 (by
    rw [map_div₀, ev, div_self (by simpa using a0)])) (((hb ⟨V, P V⟩).2 _).2.2.1 l).2.ne)
  exact hp (((hb ⟨V, p⟩).2 _).2.1.1 (logHeightLeFinrank_4 (hb ⟨V, p⟩).1 (reg p))).2

end Arithmetic.FunctionFieldValuations
