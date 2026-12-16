import P.AbcPolynomialMethod.WittTaylorShifts.WittVector
import P.AbcPolynomialMethod.WittTaylorShifts.PrimeCharP4
import P.AbcPolynomialMethod.WittTaylorShifts.SelectSelectAddSelectNot
import P.AbcPolynomialMethod.WittTaylorShifts.EvalMembership

noncomputable section

namespace ExplicitBounds.PrimeCharPCondition_6

open MvPolynomial WittVectorDegrees

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

section Ball

variable {S : Type} [CommRing S] {Φ : MulCompatibleAddSubgroups S} {α m : ℕ}

private theorem wittVectorEqW (w : WittVector p S) :
    WittVector.teichmuller p (w.coeff 0) + wittVector_47 p 0 (fun k => w.coeff (k + 1)) = w := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [wittVectorIdentity_59]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ n.succ_pos, wittVectorIdentity_55, zero_add]
  · rintro (_ | n)
    · exact Or.inr (wittVectorIdentity_59 _ _)
    · exact Or.inl (WittVector.teichmuller_coeff_pos _ _ _ n.succ_pos)

private theorem coeffMembership_14 (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι)
    (c : ι → WittVector p S) {γ τ : ℤ} {j : ℕ} (hj : j ≤ m)
    (h : ∀ i ∈ t, CoeffCondition_6 p Φ α γ m (c i)) (hc : ∀ i ∈ t, (c i).coeff j ∈ Φ.F τ)
    (hτ : (γ - α + α * j) * (p : ℤ) ^ j ≤ τ) : (∑ i ∈ t, c i).coeff j ∈ Φ.F τ := by
  simpa using add_mem (hΦ hτ (CoeffCondition_6.coeffMembership_4 hΦ t c h hj)) (sum_mem hc)

private theorem coeffConditionEval [CharP S p] (hΦ : Monotone Φ.F) {Λ σ : Type} [CommRing Λ]
    [Fintype σ] (c : Λ →+* WittVector p S) (hc : ∀ x, CoeffCondition_6 p Φ α 0 m (c x)) {κ δ g : ℕ}
    {a h : σ → WittVector p S} (ha : ∀ i, CoeffCondition_6 p Φ α κ m (a i))
    (hh : ∀ i, CoeffCondition_6 p Φ α (-(δ : ℤ)) m (h i)) (P : MvPolynomial σ Λ) (hP : P.totalDegree ≤ g) :
    CoeffCondition_6 p Φ α ((κ * g : ℕ) : ℤ) m (eval₂ c a P) ∧
      CoeffCondition_6 p Φ α ((κ * g : ℕ) - 2 * (δ : ℤ)) m
        (eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i) := by
  simp only [← wittVectorIffCoeffCondition (p := p) hΦ] at *
  exact evalMembership_4 c _ κ δ g a h P (monotoneWittVector_3 hΦ) hc
    (fun i => ⟨ha i, hh i⟩) hP

end Ball

section EtaleCoordinatesGenusCondition

variable {R : Type} [CommRing R] [Algebra K R] {s H m g : ℕ} {Φ : SharpInequalityReduction.SpaceSubmoduleMonoParentData K R s
    H} {y : R}
  {ξ : Fin s → R}

private theorem wittVectorMemPow_2 [CharP (SharpInequalityReduction.mvPolynomialInProof_51 R s m) p] (E :
    SharpInequalityReduction.IntermediateFieldAlgebraicCondition_2 p K Φ g y ξ) {α : ℕ}
    (hα : 8 * g ≤ α) {Ψ : MulCompatibleAddSubgroups (SharpInequalityReduction.mvPolynomialInProof_51 R s m)} (hΨ : Monotone Ψ.F)
    (naturalInProof_62 : ∀ (D : ℕ) r, r ∈ Φ.space D → C r ∈ Ψ.F D)
    (finiteIndexInProof_28 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - arithmeticSubmoduleMatrix_9 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    {j : ℕ} (hj : j < m)
    (ih : ∀ k < j, wittVector_69 p m E k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (SharpInequalityReduction.wittVector_65 p K (wittVector_60 p m y ξ j (wittVector_69 p m E)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  set z := wittVector_60 p m y ξ j (wittVector_69 p m E)
  set a : Option (Fin s) → WittVector p (SharpInequalityReduction.mvPolynomialInProof_51 R s m) :=
    fun o => WittVector.teichmuller p ((z o).coeff 0) with mvPowerSeriesSlice
  set h : Option (Fin s) → WittVector p (SharpInequalityReduction.mvPolynomialInProof_51 R s m) :=
    fun o => wittVector_47 p 0 (fun k => (z o).coeff (k + 1)) with hHEqSum
  have hz : z = a + h := funext fun o => (wittVectorEqW (z o)).symm
  have hz0Impl : ∀ o, (z o).coeff 0 = C (o.elim y ξ) := by rintro (_ | i) <;> rfl
  have hα' : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  set τ : ℤ := (α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)
  have hle : ∀ x : ℤ, x ≤ α * (j + 1) - 5 * g → x * (p : ℤ) ^ (j + 1) ≤ τ :=
    fun x hx => mul_le_mul_of_nonneg_right hx (by positivity)
  have hjm : j + 1 ≤ m := hj
  have hc : ∀ α' x, CoeffCondition_6 p Ψ α' 0 m (coeffEqSupport p K (SharpInequalityReduction.mvPolynomialInProof_51 R s m) x) := by
    intro α' x k _
    rw [coeffEqSupport, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    exact hΨ (by positivity) (naturalInProof_62 0 _ (algebraMapMemSpace Φ _))
  have ha : ∀ α' o, CoeffCondition_6 p Ψ α' ((1 : ℕ) : ℤ) m (a o) := by
    rintro α' o (_ | k) _
    · simp only [mvPowerSeriesSlice, WittVector.teichmuller_coeff_zero, hz0Impl]
      have : o.elim y ξ ∈ Φ.space 1 := by rcases o with _ | i; exacts [E.mem.1, E.mem.2.1 i]
      simpa using naturalInProof_62 1 _ this
    · rw [mvPowerSeriesSlice, WittVector.teichmuller_coeff_pos _ _ _ k.succ_pos]; exact zero_mem _
  have hh : ∀ o, CoeffCondition_6 p Ψ α (-((3 * g : ℕ) : ℤ)) m (h o) := by
    rintro o (_ | k) hk
    · exact zero_mem _
    rw [hHEqSum, wittVectorIdentity_55]
    rcases o with _ | i
    · change wittVector_72 j (wittVector_69 p m E) k ∈ _
      by_cases hkj : k < j
      · rw [wittVector_72, ite_eq_left hkj]; exact hΨ (le_of_eq (by push_cast; ring)) (ih k hkj)
      · rw [wittVector_72, ite_eq_right hkj]; exact zero_mem _
    · change wittVector_72 j (wittVector_67 m R i) k ∈ _
      by_cases hkj : k < j
      · rw [wittVector_72, ite_eq_left hkj, wittVector_67, dite_eq_left (by omega)]
        refine hΨ ?_ (finiteIndexInProof_28 (i, ⟨k, by omega⟩))
        have : (3 * g : ℤ) ≤ arithmeticSubmoduleMatrix_9 g E.i₀ i := by
          unfold arithmeticSubmoduleMatrix_9; split_ifs <;> push_cast <;> omega
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · rw [wittVector_72, ite_eq_right hkj]; exact zero_mem _
  have algOfSize_108 : ∀ o, (h o).coeff (j + 1) = 0 := by
    rintro (_ | i) <;> simp [hHEqSum, wittVectorIdentity_55, z, wittVector_60, wittVector_72]
  have boundedDegree_141 : E.P.totalDegree ≤ g := E.hTotalDegreeLtG.le
  have hdegImpl : ∀ o, (pderiv o E.P).totalDegree ≤ g :=
    fun o => (pderivEqZero o E.P).trans boundedDegree_141
  have hI : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g →
      AnalyticAtCondition Ψ (g : ℤ) m (SharpInequalityReduction.wittVector_65 p K a Q) := by
    intro Q hQ k hk
    have := (coeffConditionEval hΨ (α := 0) (coeffEqSupport p K (SharpInequalityReduction.mvPolynomialInProof_51 R s m)) (hc 0) (κ := 1)
        (δ := 0)
      (h := 0) (ha 0) (fun _ => CoeffCondition_6.aevalIff) Q hQ).1 k hk
    simpa [SharpInequalityReduction.wittVector_65] using this
  have hWittVectorIdentity_15 : (SharpInequalityReduction.wittVector_65 p K a E.P).coeff 0 = 0 := by
    rw [wittVectorIdentity_38 (IsScalarTower.toAlgHom K R (SharpInequalityReduction.mvPolynomialInProof_51 R s m)) a
        (fun o => o.elim y ξ)
      (fun o => by simp [mvPowerSeriesSlice, hz0Impl, MvPolynomial.algebraMap_eq]) E.P, E.evalEqZero_9, map_zero]
  have hPa : CoeffCondition_6 p Ψ α ((g : ℤ) - α) m (SharpInequalityReduction.wittVector_65 p K a E.P) :=
    CoeffCondition_6.coeffCondition_14 hΨ (hI _ boundedDegree_141) hWittVectorIdentity_15
  set b : Option (Fin s) → WittVector p (SharpInequalityReduction.mvPolynomialInProof_51 R s m) :=
      fun o => SharpInequalityReduction.wittVector_65 p K a (pderiv o E.P)
  set tb : Option (Fin s) → WittVector p (SharpInequalityReduction.mvPolynomialInProof_51 R s m) :=
    fun o => WittVector.teichmuller p ((b o).coeff 0) with wittVectorTeichmuller_12
  set vb : Option (Fin s) → WittVector p (SharpInequalityReduction.mvPolynomialInProof_51 R s m) :=
    fun o => wittVector_47 p 0 (fun k => (b o).coeff (k + 1)) with wittVectorCoeff_7
  have htbImpl : ∀ o, CoeffCondition_6 p Ψ α (g : ℤ) m (tb o) := by
    refine fun o => CoeffCondition_6.coeffCondition_11 hΨ ?_
    rintro (_ | k) hk
    · simpa [wittVectorTeichmuller_12] using hI _ (hdegImpl o) 0 (Nat.zero_le _)
    · rw [wittVectorTeichmuller_12, WittVector.teichmuller_coeff_pos _ _ _ k.succ_pos]; exact zero_mem _
  have hvb : ∀ o, CoeffCondition_6 p Ψ α ((g : ℤ) - α) m (vb o) := by
    refine fun o => CoeffCondition_6.coeffCondition_14 hΨ ?_ (wittVectorIdentity_59 _ _)
    rintro (_ | k) hk
    · rw [wittVectorCoeff_7, wittVectorIdentity_59]; exact zero_mem _
    · rw [wittVectorCoeff_7, wittVectorIdentity_55]; exact hI _ (hdegImpl o) (k + 1) hk
  set rem := eval₂ (coeffEqSupport p K (SharpInequalityReduction.mvPolynomialInProof_51 R s m)) (a + h) E.P - eval₂ (coeffEqSupport p K
      (SharpInequalityReduction.mvPolynomialInProof_51 R s m)) a E.P -
    ∑ o, eval₂ (coeffEqSupport p K (SharpInequalityReduction.mvPolynomialInProof_51 R s m)) a (pderiv o E.P) * h o
  have hR : CoeffCondition_6 p Ψ α ((1 * g : ℕ) - 2 * ((3 * g : ℕ) : ℤ)) m rem :=
    (coeffConditionEval hΨ (coeffEqSupport p K (SharpInequalityReduction.mvPolynomialInProof_51 R s m)) (hc α) (ha α) hh E.P boundedDegree_141).2
  have hsplit : SharpInequalityReduction.wittVector_65 p K z E.P = SharpInequalityReduction.wittVector_65 p K a E.P + ∑ o, tb o * h o + ∑ o,
      vb o * h o + rem := by
    have e : ∀ o, eval₂ (coeffEqSupport p K (SharpInequalityReduction.mvPolynomialInProof_51 R s m)) a (pderiv o E.P) * h o = tb o * h
        o + vb o * h o :=
      fun o => by rw [← add_mul]; exact congrArg (· * h o) (wittVectorEqW (b o)).symm
    simp only [rem, e, Finset.sum_add_distrib, hz, SharpInequalityReduction.wittVector_65]
    abel
  have h2 : CoeffCondition_6 p Ψ α ((g : ℤ) + -((3 * g : ℕ) : ℤ)) m (∑ o, tb o * h o) :=
    CoeffCondition_6.mprInProof hΨ fun o _ => (htbImpl o).mul hΨ (hh o)
  have h3 : CoeffCondition_6 p Ψ α ((g : ℤ) - α + -((3 * g : ℕ) : ℤ)) m (∑ o, vb o * h o) :=
    CoeffCondition_6.mprInProof hΨ fun o _ => (hvb o).mul hΨ (hh o)
  have c2 : (∑ o, tb o * h o).coeff (j + 1) ∈ Ψ.F τ := by
    refine coeffMembership_14 hΨ _ _ hjm (fun o _ => (htbImpl o).mul hΨ (hh o)) (fun o _ => ?_)
      (hle _ (by push_cast; linarith))
    rw [wittVectorTeichmuller_12, wittVectorEqCoeff, algOfSize_108, mul_zero]; exact zero_mem _
  have c3Impl : (∑ o, vb o * h o).coeff (j + 1) ∈ Ψ.F τ :=
    hΨ (hle _ (by push_cast; linarith)) (h3 (j + 1) hjm)
  rw [hsplit]
  have := coeffMembership_14 hΨ (Finset.univ : Finset (Fin 4))
    ![SharpInequalityReduction.wittVector_65 p K a E.P, ∑ o, tb o * h o, ∑ o, vb o * h o, rem] (γ := (g : ℤ)) hjm
    (by
      intro i _
      fin_cases i
      · exact hPa.mono hΨ (by linarith)
      · exact h2.mono hΨ (by push_cast; linarith)
      · exact h3.mono hΨ (by push_cast; linarith)
      · exact hR.mono hΨ (by push_cast; linarith))
    (by
      intro i _
      fin_cases i
      · exact hΨ (hle _ (by push_cast; linarith)) (hPa (j + 1) hjm)
      · exact c2
      · exact c3Impl
      · exact hΨ (hle _ (by push_cast; linarith)) (hR (j + 1) hjm))
    (hle _ (by push_cast; linarith))
  simpa [Fin.sum_univ_four, add_assoc] using this

private theorem powMembership_33 [CharP (SharpInequalityReduction.mvPolynomialInProof_51 R s m) p] (E : SharpInequalityReduction.IntermediateFieldAlgebraicCondition_2 p K
    Φ g y ξ) {α : ℕ}
    (hα : 8 * g ≤ α) {Ψ : MulCompatibleAddSubgroups (SharpInequalityReduction.mvPolynomialInProof_51 R s m)} (hΨ : Monotone Ψ.F)
    (naturalInProof_62 : ∀ (D : ℕ) r, r ∈ Φ.space D → C r ∈ Ψ.F D)
    (finiteIndexInProof_28 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - arithmeticSubmoduleMatrix_9 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (hg : 0 < g) (j : ℕ) (hj : j < m) :
    C (E.elimPderiv_2 ^ p ^ (j + 1)) * wittVector_69 p m E j ∈
        Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) ∧
      wittVector_69 p m E j ∈ Ψ.F ((α * (j + 1) - 3 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  have hT := wittVectorMemPow_2 E hα hΨ naturalInProof_62 finiteIndexInProof_28 hj fun k hk => (IH k hk (by omega)).2
  have hslImpl : ∀ o, sumPolynomialInProof_2 p E o ∈ Φ.space (g - 1) := fun o =>
    Φ.mono (by have := pderivEqZero o E.P; have := E.hTotalDegreeLtG; omega)
      (spaceMembership_3 Φ p (by rintro (_ | i); exacts [E.mem.1, E.mem.2.1 i]) _)
  have hw : -E.u' ∈ Φ.space 1 := neg_mem E.mem.2.2.2
  have boundedDegree_139 : E.elimPderiv_2 * E.u = -E.u' := by
    have := E.hElimEqOne
    simp only [SharpInequalityReduction.IntermediateFieldAlgebraicCondition_2.elimPderiv_2]
    linear_combination (-E.u') * this
  set q := p ^ (j + 1) with circleMapInProof_6
  set S := ∑ i, C (sumPolynomialInProof_2 p E (some i) ^ q) * wittVector_67 m R i j
  set T := (SharpInequalityReduction.wittVector_65 p K (wittVector_60 p m y ξ j (wittVector_69 p m E)) E.P).coeff (j + 1)
  have key : C (E.elimPderiv_2 ^ q) * wittVector_69 p m E j = -(C ((-E.u') ^ q) * S + C ((-E.u') ^
      q) * T) := by
    rw [succEqEq, sumPolynomialWittVector, ← boundedDegree_139, mul_pow, map_mul]; ring
  have hS : C ((-E.u') ^ q) * S ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    rw [← mul_assoc, ← map_mul, ← mul_pow, wittVector_67, dite_eq_left hj]
    by_cases hi : i = E.i₀
    · subst hi
      have h1 : -E.u' * sumPolynomialInProof_2 p E (some E.i₀) = -1 := by
        have := E.spaceInProof_44; simp only [sumPolynomialInProof_2]; linear_combination -this
      rw [h1]
      refine hΨ (le_of_eq ?_) (Ψ.mul (naturalInProof_62 _ _ (powMemSpace Φ (neg_mem Φ.one_mem) q)) (finiteIndexInProof_28 _))
      simp [arithmeticSubmoduleMatrix_9]
    · have hC := naturalInProof_62 _ _ (powMemSpace Φ
        (Φ.mono (show 1 + (g - 1) ≤ 4 * g by omega) (Φ.mul_mem hw (hslImpl (some i)))) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC (finiteIndexInProof_28 _))
      simp only [arithmeticSubmoduleMatrix_9, ite_eq_right hi, circleMapInProof_6]; push_cast; ring
  have hTuImpl : C ((-E.u') ^ q) * T ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    refine hΨ ?_ (Ψ.mul (naturalInProof_62 _ _ (powMemSpace Φ hw q)) hT)
    have hg' : (1 : ℤ) ≤ g := by exact_mod_cast hg
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    rw [circleMapInProof_6]; push_cast; nlinarith
  have h1 : C (E.elimPderiv_2 ^ q) * wittVector_69 p m E j ∈
      Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [key]; exact neg_mem (add_mem hS hTuImpl)
  refine ⟨h1, ?_⟩
  have e : wittVector_69 p m E j = C (E.elimPderiv ^ q) * (C (E.elimPderiv_2 ^ q) * wittVector_69 p
      m E j) := by
    rw [← mul_assoc, ← map_mul, ← mul_pow, mulEqOne_32, one_pow, map_one, one_mul]
  rw [e]
  refine hΨ (le_of_eq ?_) (Ψ.mul (naturalInProof_62 _ _ (powMemSpace Φ (spaceMembership E hg) q)) h1)
  rw [circleMapInProof_6]; push_cast; ring

end EtaleCoordinatesGenusCondition

theorem coeffEqEval_7 {s g H m : ℕ} {R : Type} [CommRing R] [Algebra K R] {Φ :
    SharpInequalityReduction.SpaceSubmoduleMonoParentData K R s H}
    {y : R} {ξ : Fin s → R} (E : SharpInequalityReduction.IntermediateFieldAlgebraicCondition_2 p K Φ g y ξ) (hg : 0 < g) :
    ∃ η : Fin m → SharpInequalityReduction.mvPolynomialInProof_51 R s m,
      (∀ α ≥ 8 * g, ∀ j : Fin m, FinsuppWeightCoeffCondition p K Φ g α E.i₀
        ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
        (C (E.elimPderiv_2 ^ p ^ ((j : ℕ) + 1)) * η j)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A)
        (x : Fin s → WittVector p A), Y.coeff 0 = f y → (∀ i, (x i).coeff 0 = f (ξ i)) →
        (∀ j ≤ m, (SharpInequalityReduction.wittVector_65 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) →
        ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) =
          eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η j) := by
  refine ⟨fun j => wittVector_69 p m E j, fun α hα j => ?_, fun A _ _ f Y x hY hx hP j =>
    coeffEqEval_4 E f Y x hY hx hP (j + 1) j.isLt j (Nat.lt_succ_self _)⟩
  rw [← iffIff_3]
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (SharpInequalityReduction.mvPolynomialInProof_51 R s m) :=
      ⟨fun a b => by ext; exact Subsingleton.elim _ _⟩
    rw [Subsingleton.elim (C _ * _) 0]
    exact zero_mem _
  have : CharP (SharpInequalityReduction.mvPolynomialInProof_51 R s m) p := charP_of_injective_algebraMap' K p
  exact (powMembership_33 E hα (monotoneInProof_27 Φ m g α E.i₀) (coeffCAbsurdMem Φ m g α E.i₀)
    (powMembership_22 Φ m g α E.i₀) hg j j.isLt).1

end ExplicitBounds.PrimeCharPCondition_6
