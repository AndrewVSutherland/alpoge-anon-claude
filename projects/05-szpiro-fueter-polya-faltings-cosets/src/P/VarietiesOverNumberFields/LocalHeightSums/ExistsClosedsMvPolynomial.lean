module
public import P.VarietiesOverNumberFields.RegularFunctions.ArithmeticCondition
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.ArithmeticCondition_9
open NumberField Module TopologicalSpace Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Variety

private theorem coeffLeSupport {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : Bounded e H)
    (s : σ →₀ ℕ) : (H.coeff s).natAbs ≤ 2 ^ e := by
  classical
  by_cases hs : s ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs)
      (fun _ _ => Nat.zero_le _) hs).trans hH.2
  · rw [MvPolynomial.mem_support_iff, not_not] at hs
    simp [hs]

private theorem coeffMemIcc {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : Bounded e H)
    (s : σ →₀ ℕ) : H.coeff s ∈ Set.Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
  have h : ((H.coeff s).natAbs : ℤ) ≤ 2 ^ e := by exact_mod_cast coeffLeSupport hH s
  rw [Int.natCast_natAbs] at h
  exact abs_le.mp h

private theorem logBound_6 {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : Bounded e H)
    {s : σ →₀ ℕ} (hs : s ∈ H.support) (i : σ) : s i ≤ e :=
  (MvPolynomial.monomial_le_degreeOf i hs).trans ((MvPolynomial.degreeOf_le_totalDegree H i).trans hH.1)

private theorem mvPolynomialBoundedDegree_3 (σ : Type) [Finite σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | Bounded e H}.Finite := by
  classical
  have hT : (Set.univ.pi fun _ : σ → Fin (e + 1) => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine Set.Finite.of_finite_image (f := fun H : MvPolynomial σ ℤ => fun v : σ → Fin (e + 1) =>
    H.coeff (Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ))) (hT.subset ?_) ?_
  · rintro _ ⟨H, hH, rfl⟩ v -
    exact coeffMemIcc hH _
  · intro H hH H' hHImpl hMulEqUnits_3
    ext s
    by_cases hs : s ∈ H.support ∨ s ∈ H'.support
    · have key : ∀ i, s i < e + 1 := fun i =>
        Nat.lt_succ_of_le (hs.elim (fun h => logBound_6 hH h i) fun h => logBound_6 hHImpl h i)
      have h := congrFun hMulEqUnits_3 fun i => ⟨s i, key i⟩
      simpa only [Fin.val_mk, Finsupp.equivFunOnFinite_symm_coe] using h
    · rw [not_or, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_not, not_not] at hs
      rw [hs.1, hs.2]

private theorem regAtEqMvPolynomial {k : Type} [Field k] {V : Variety k} {F : Type} [Field F] [Algebra k F]
    (P : V.Point F) {σ : Type} (τ : σ → V.K) (hτ : ∀ j, RegAt P.pt (τ j)) (H : MvPolynomial σ ℤ) :
    RegAt P.pt (MvPolynomial.aeval τ H) ∧
      P.value (MvPolynomial.aeval τ H) = MvPolynomial.aeval (P.value ∘ τ) H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have h : MvPolynomial.aeval τ (MvPolynomial.C a) = algebraMap k V.K (a : k) := by
      rw [MvPolynomial.aeval_C, eq_intCast, map_intCast]
    refine ⟨h ▸ regAtAlgebraMap _ _, ?_⟩
    rw [h, P.schemeIdentity]
    simp
  | add p r hp hr =>
    rw [map_add, map_add, P.valueIdentity_2 hp.1 hr.1, hp.2, hr.2]
    exact ⟨(localRingImpl P.pt).add_mem hp.1 hr.1, rfl⟩
  | mul_X p j hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, P.mulDistinct hp.1 (hτ j), hp.2]
    exact ⟨(localRingImpl P.pt).mul_mem hp.1 (hτ j), rfl⟩

private def closedsInProof {X : Type} [TopologicalSpace X] (U : Opens X) : Closeds X :=
  ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩

private theorem closedsNeTop {X : Type} [TopologicalSpace X] {U : Opens X} {x : X} (hx : x ∈ U) :
    closedsInProof U ≠ ⊤ := by
  intro h
  have : x ∈ (closedsInProof U : Set X) := by rw [h, Closeds.coe_top]; trivial
  exact this hx

theorem existsClosedsMvPolynomial (hU : ClosedsSupportIdentityCondition) {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ}
    (𝒜 : V.Atlas q s) (h𝒜 : ∀ i, ∃ x, x ∈ (𝒜.U i).1) (E : Finset ℕ) (Φ : Finset V.K) (hΦ : 0 ∉ Φ) {ι : Type}
    [Finite ι] (D : ι → V.Divisor) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F), P.pt ∉ Z →
        (∀ i, P.pt ∈ (𝒜.U i).1) ∧ (∀ f ∈ Φ, IsUnitAt P.pt f) ∧ (∀ a, P.pt ∉ (D a).supportIdentity_2) ∧
          ∀ e ∈ E, ¬ Exceptional e (P.value ∘ 𝒜.τ) := by
  obtain ⟨hunits, hsupp, hunion⟩ := hU k V
  set S : Set (MvPolynomial (Fin V.dim) ℤ) := {H | H ≠ 0 ∧ ∃ e ∈ E, Bounded e H}
  have hSfinImpl : S.Finite := by
    refine (Set.Finite.biUnion E.finite_toSet fun e _ => mvPolynomialBoundedDegree_3 (Fin V.dim) e).subset ?_
    rintro H ⟨-, e, he, hH⟩
    exact Set.mem_biUnion he hH
  have hNeInProof : ∀ H ∈ S, MvPolynomial.aeval 𝒜.τ H ≠ 0 := by
    rintro H ⟨hH, -⟩ h
    have h' : MvPolynomial.aeval 𝒜.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
      rw [MvPolynomial.aeval_map_algebraMap, h]
    have h0 := (algebraicIndependent_iff.1 𝒜.independent) _ h'
    exact hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h0.trans (map_zero _).symm))
  set Ψ : Set V.K := (Φ : Set V.K) ∪ (fun H => MvPolynomial.aeval 𝒜.τ H) '' S
  have hFiniteToSetIdentity : Ψ.Finite := Φ.finite_toSet.union (hSfinImpl.image _)
  have hXIdentity_4 : (0 : V.K) ∉ Ψ := by
    rintro (h | ⟨H, hH, h⟩)
    · exact hΦ h
    · exact hNeInProof H hH h
  obtain ⟨Z₀, dependsOnInProof_13, hHunits⟩ := hunits Ψ hFiniteToSetIdentity hXIdentity_4
  choose ZsImpl hZs hsuppInProof_2 using fun a => hsupp (D a)
  let closedsElim : Unit ⊕ Fin (q + 1) ⊕ ι → Closeds V.X
    | .inl _ => Z₀
    | .inr (.inl i) => closedsInProof (𝒜.U i).1
    | .inr (.inr a) => ZsImpl a
  have hallImpl : ∀ j, closedsElim j ≠ ⊤ := by
    rintro (_ | i | a)
    · exact dependsOnInProof_13
    · obtain ⟨x, hx⟩ := h𝒜 i
      exact closedsNeTop hx
    · exact hZs a
  obtain ⟨Z, hZImpl, hZLePow⟩ := hunion _ closedsElim hallImpl
  refine ⟨Z, hZImpl, fun F _ _ _ P hP => ?_⟩
  have hoff : ∀ j, P.pt ∉ (closedsElim j : Set V.X) := fun j h => hP (hZLePow j h)
  have hU' : ∀ i, P.pt ∈ (𝒜.U i).1 := fun i => by
    by_contra h
    exact hoff (.inr (.inl i)) h
  have hMatrixIdentity_35 : ∀ f ∈ Ψ, IsUnitAt P.pt f := hHunits P.pt (hoff (.inl ()))
  refine ⟨hU', fun f hf => hMatrixIdentity_35 f (Or.inl hf), fun a h => hoff (.inr (.inr a)) (hsuppInProof_2 a h), ?_⟩
  rintro e he ⟨H, hH0, boundedDegree_138, hzeroImpl⟩
  have hτ : ∀ l, RegAt P.pt (𝒜.τ l) := fun l =>
    ((𝒜.coordinates 0) _).2 (Algebra.subset_adjoin (R := k) (Set.mem_range_self (𝒜.base l))) P.pt (hU' 0)
  have hvalImpl := (regAtEqMvPolynomial P 𝒜.τ hτ H).2
  have hunit := hMatrixIdentity_35 _ (Or.inr ⟨H, ⟨hH0, e, he, boundedDegree_138⟩, rfl⟩)
  exact (P.valueIff.2 hunit) (hvalImpl.trans hzeroImpl)

end Arithmetic.CompleteVarieties.ArithmeticCondition_9
