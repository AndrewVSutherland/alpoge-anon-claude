module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.ArithmeticAction

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.UltrafilterTendstoTendstoCharZero.AevalAlgEquivToAddPowTheory
open NumberField MvPolynomial
variable (S : UltrafilterTendstoTendstoCharZero)

theorem xIdentity_99 {A M X : Type} [AddCommGroup A] [Group M] [MulAction M X]
    {H : AddSubgroup A} (hH : NumberFieldCondition H) (τ : Multiplicative H →* M) {x : X}
    (hx : (Set.range fun b => τ b • x).Finite) (b : Multiplicative H) : τ b • x = x := by
  classical
  set n := hx.toFinset.card with hn
  have hfix : ∀ (c : Multiplicative H) (i j : ℕ), i < j → j ≤ n → τ c ^ i • x = τ c ^ j • x →
      τ c ^ n.factorial • x = x := by
    intro c i j hij hjn he
    have hd : τ c ^ (j - i) • x = x := by
      refine smul_left_cancel (τ c ^ i) ?_
      rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hij.le, he]
    obtain ⟨q, hq⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hij) ((Nat.sub_le _ _).trans hjn)
    rw [hq, pow_mul]
    exact MulAction.mem_stabilizer_iff.1 (Subgroup.pow_mem _ (MulAction.mem_stabilizer_iff.2 hd) q)
  have key : ∀ c : Multiplicative H, τ c ^ n.factorial • x = x := by
    intro c
    obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (n + 1)) (t := hx.toFinset) (f := fun j => τ c ^ j • x)
      (by rw [Finset.card_range]; exact Nat.lt_succ_self _)
      (fun j _ => hx.mem_toFinset.2 ⟨c ^ j, by simp only [map_pow]⟩)
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hfix c i j h hj he
    · exact hfix c j i h hi he.symm
  obtain ⟨s, hs, hm⟩ := hH n.factorial (Nat.factorial_ne_zero n) _ (Multiplicative.toAdd b).2
  have hb : b = Multiplicative.ofAdd (⟨s, hs⟩ : H) ^ n.factorial := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd]
    exact Subtype.ext (by simp [hm])
  rw [hb, map_pow]
  exact key _

theorem arithmeticActionIdentity (σ τ : S.E ≃ₐ[S.k] S.E) : S.arithmeticActionImpl (σ * τ) = S.arithmeticActionImpl σ * S.arithmeticActionImpl τ := by
  ext p
  change S.G.map S.homogeneous ((σ * τ : S.E ≃ₐ[S.k] S.E) : S.E →ₐ[S.k] S.E) p =
    S.G.map S.homogeneous (σ : S.E →ₐ[S.k] S.E) (S.G.map S.homogeneous (τ : S.E →ₐ[S.k] S.E) p)
  rw [LogForms.GroupLaw.hIdentity]
  rfl

theorem arithmeticActionEqEval : S.arithmeticActionImpl 1 = 1 := by
  ext p
  change S.G.map S.homogeneous ((1 : S.E ≃ₐ[S.k] S.E) : S.E →ₐ[S.k] S.E) p = p
  exact LogForms.Point.SrcCompatAevalIffTgtData.ext
    (LogForms.GroupLaw.pointGtHIdentityGt S.G S.homogeneous _ (LogForms.Point.repInProof p)) (LogForms.Point.repInProof p)

theorem jNeArithmeticAction (σ : S.E ≃ₐ[S.k] S.E) (p : S.G.Point S.E) : ∃ j : ℕ, j ≠ 0 ∧ (S.arithmeticActionImpl σ ^ j) p = p := by
  classical
  have hpowImpl : ∀ j : ℕ, S.arithmeticActionImpl σ ^ j = S.arithmeticActionImpl (σ ^ j) := by
    intro j
    induction j with
    | zero => rw [pow_zero, pow_zero, arithmeticActionEqEval]
    | succ j ih => rw [pow_succ, pow_succ, arithmeticActionIdentity, ih]
  set x := p.1.rep with hx
  have hfin : (Set.pi Set.univ fun l => (minpoly S.k (x l)).rootSet S.E).Finite :=
    Set.Finite.pi fun l => Polynomial.rootSet_finite _ _
  have hmem : ∀ j : ℕ, (fun l => (σ ^ j) (x l)) ∈ Set.pi Set.univ fun l => (minpoly S.k (x l)).rootSet S.E := by
    intro j l _
    have hint : IsIntegral S.k (x l) := Algebra.IsIntegral.isIntegral _
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero hint, ?_⟩
    rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]
  obtain ⟨i, j, hij, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun j : ℕ => fun l => (σ ^ j) (x l)) hmem hfin
  refine ⟨j - i, (Nat.sub_pos_of_lt hij).ne', ?_⟩
  have hx' : (fun l => ((σ ^ (j - i) : S.E ≃ₐ[S.k] S.E) : S.E →ₐ[S.k] S.E) (x l)) = x := funext fun l => by
    have hl := congrFun he l
    apply (σ ^ i).injective
    change (σ ^ i) ((σ ^ (j - i)) (x l)) = (σ ^ i) (x l)
    rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le]
    exact hl.symm
  rw [hpowImpl]
  change S.G.map S.homogeneous ((σ ^ (j - i) : S.E ≃ₐ[S.k] S.E) : S.E →ₐ[S.k] S.E) p = p
  have h := LogForms.GroupLaw.pointGtHIdentityGt S.G S.homogeneous ((σ ^ (j - i) : S.E ≃ₐ[S.k] S.E) : S.E →ₐ[S.k] S.E)
    (LogForms.Point.repInProof p)
  rw [← hx, hx'] at h
  exact LogForms.Point.SrcCompatAevalIffTgtData.ext h (LogForms.Point.repInProof p)

theorem isIntegralIffMonic (O : ValuationSubring S.E) {p : S.G.Point S.E} {x} (h : p.SrcCompatAevalIffTgtData x) :
    S.Integral O p ↔ IntegralAtImpl S.ω.Λ O x := by
  constructor
  · rintro ⟨y, hy, hyO, o, ho, hvImpl⟩
    obtain ⟨u, hu, rfl⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange h hy
    have hy0 : (u • x) o ≠ 0 := fun h0 => by simp [h0] at hvImpl
    have hx0 : x o ≠ 0 := fun h0 => hy0 (by simp [h0])
    refine ⟨o, ho, hx0, fun l => ?_⟩
    have hq : x l / x o = (u • x) l / (u • x) o := by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_div_mul_left _ _ hu]
    rw [hq, ← O.valuation_le_one_iff, map_div₀, hvImpl, div_one, O.valuation_le_one_iff]
    exact hyO l
  · rintro ⟨o, ho, hx0, hxl⟩
    refine ⟨(x o)⁻¹ • x, LogForms.Point.SrcCompatAevalIffTgtData.smul h (inv_ne_zero hx0), fun l => ?_, o, ho, ?_⟩
    · simpa [div_eq_inv_mul] using hxl l
    · simp [inv_mul_cancel₀ hx0]

theorem AddSubgroupOfFiniteIndexCondition.nNeAddSubgroup {H₀ H : AddSubgroup (S.G.Point S.E)} (h : S.AddSubgroupOfFiniteIndexCondition H₀ H) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ p ∈ H, n • p ∈ H₀ := by
  obtain ⟨-, hfi, -⟩ := h
  refine ⟨(H₀.addSubgroupOf H).index, hfi.index_ne_zero, fun p hp => ?_⟩
  have := AddSubgroup.nsmul_index_mem (H₀.addSubgroupOf H) (⟨p, hp⟩ : H)
  rwa [AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_nsmul] at this

end Corollaries.LogCotangent.UltrafilterTendstoTendstoCharZero.AevalAlgEquivToAddPowTheory
