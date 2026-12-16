module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.NcardConditionCardConditionCondition

@[expose] public section

noncomputable section

namespace Arithmetic.WittVectorMethod.CharPAuxiliary

namespace ArithmeticSubmoduleMatrixCondition_3

open MvPolynomial WittVectorDegrees

section wittVector_124

def stepTerminationBy {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then stepTerminationBy step k else 0) j
termination_by j

theorem stepIdentity_26 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (hstepImpl : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    stepTerminationBy step j = step (stepTerminationBy step) j := by
  rw [stepTerminationBy]
  exact hstepImpl _ _ _ fun k hk => by simp [hk]

end wittVector_124

section Degree

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem powMemSpace (Φ : TotalDegreeTopCondition K R s H) {x : R} {a : ℕ} (hx : x ∈ Φ.F a) (n : ℕ) :
    x ^ n ∈ Φ.F (n * a) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact Φ.mul ih hx

theorem evalMembership_18 (Φ : TotalDegreeTopCondition K R s H) {Λ σ : Type} [CommRing Λ] (c : Λ →+* R)
    (hc : ∀ r, c r ∈ Φ.F 0) (x : σ → R) (hx : ∀ v, x v ∈ Φ.F 1) {Q : MvPolynomial σ Λ} {d : ℕ}
    (hQ : Q.totalDegree ≤ d) : eval₂ c x Q ∈ Φ.F d := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun b hb => ?_
  have hprodImpl : ∀ t : Finset σ, ∏ v ∈ t, x v ^ b v ∈ Φ.F (∑ v ∈ t, b v) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using Φ.one
    | insert v t hvImpl ih =>
      rw [Finset.prod_insert hvImpl, Finset.sum_insert hvImpl]
      simpa using Φ.mul (powMemSpace Φ (hx v) (b v)) ih
  have hle : ∑ v ∈ b.support, b v ≤ d := (le_totalDegree hb).trans hQ
  exact Φ.mono hle (by simpa using Φ.mul (hc (Q.coeff b)) (hprodImpl b.support))

theorem pderivEqZero {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hb))
  have e := tsub_add_cancel_of_le (tsub_le_self : b - Finsupp.single i 1 ≤ b)
  conv_rhs => rw [← e]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

end Degree

section Basic

theorem wittVectorIdentity_38 (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {R : Type} [CommRing R]
    [Algebra K R] {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
    (b : σ → WittVector p A) (x : σ → R) (hb : ∀ v, (b v).coeff 0 = f (x v))
    (Q : MvPolynomial σ (WittVector p K)) : (wittVector_22 p K b Q).coeff 0 = f (evalIffAeval_2 p K x Q) := by
  change WittVector.constantCoeff (eval₂ (coeffEqSupport p K A) b Q) = f.toRingHom (eval₂ _ x Q)
  rw [eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext r
    show (WittVector.map (algebraMap K A) r).coeff 0 = f (algebraMap K R (r.coeff 0))
    rw [WittVector.map_coeff, AlgHom.commutes]
  · funext v
    exact hb v

theorem subsemiringDepEqCoeff {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (subsemiringDep.algebraicIndependentEqZero j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl

end Basic

section Witt

variable (p : ℕ) {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R]

variable {s : ℕ}

def wittVector_60 (y : R) (ξ : Fin s → R) (m : ℕ) (e : ℕ → mvPolynomialWittVector_2 R s m) (o : Option (Fin s)) :
    WittVector p (mvPolynomialWittVector_2 R s m) :=
  o.elim (inlIdentity p (C y) fun k : Fin m => e k) fun i => inlIdentity p (C (ξ i)) fun k => X (i, k)

theorem wittVectorEqElim_2 (y : R) (ξ : Fin s → R) (m : ℕ) (e : ℕ → mvPolynomialWittVector_2 R s m) (o : Option (Fin s)) :
    (wittVector_60 p y ξ m e o).coeff 0 = C (o.elim y ξ) := by
  rcases o with _ | i <;> rfl

theorem wittVectorIdentity_148 (y : R) (ξ : Fin s → R) {m : ℕ} (e : ℕ → mvPolynomialWittVector_2 R s m) {n : ℕ}
    (hn : n < m) : (wittVector_60 p y ξ m e none).coeff (n + 1) = e n := by
  show (if h : n < m then e (⟨n, h⟩ : Fin m) else 0) = e n
  simp [hn]

theorem wittVectorIdentity_164 (y : R) (ξ : Fin s → R) {m : ℕ} (e : ℕ → mvPolynomialWittVector_2 R s m) (i : Fin s)
    {n : ℕ} (hn : n < m) : (wittVector_60 p y ξ m e (some i)).coeff (n + 1) = X (i, ⟨n, hn⟩) := by
  show (if h : n < m then (X (i, ⟨n, h⟩) : mvPolynomialWittVector_2 R s m) else 0) = _
  simp [hn]

theorem subsemiringDepIdentity_3 (y : R) (ξ : Fin s → R) {m : ℕ} {e e' : ℕ → mvPolynomialWittVector_2 R s m} {j : ℕ}
    (h : ∀ k < j, e k = e' k) (o : Option (Fin s)) :
    subsemiringDep.algebraicIndependentEqZero j (wittVector_60 p y ξ m e o) = subsemiringDep.algebraicIndependentEqZero j (wittVector_60 p y ξ m e' o) := by
  rcases o with _ | i
  · refine WittVector.ext fun n => ?_
    rw [subsemiringDepEqCoeff, subsemiringDepEqCoeff]
    split_ifs with hn
    · rcases n with _ | n
      · rfl
      · show (if h : n < m then e (⟨n, h⟩ : Fin m) else 0) =
          (if h : n < m then e' (⟨n, h⟩ : Fin m) else 0)
        split_ifs with hm
        · exact h n (by omega)
        · rfl
    · rfl
  · rfl

variable [Fact p.Prime] {H g : ℕ} {Φ : TotalDegreeTopCondition K R s H} {y : R} {ξ : Fin s → R}

def elimPderiv_3 (E : MvPolynomialWittVectorDegJacData p K Φ g y ξ) (m : ℕ) (e : ℕ → mvPolynomialWittVector_2 R s m) (j : ℕ) : mvPolynomialWittVector_2 R s m :=
  -C (E.u ^ p ^ (j + 1)) *
    (∑ i, C (evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) ^ p ^ (j + 1)) *
        (wittVector_60 p y ξ m e (some i)).coeff (j + 1) +
      (wittVector_22 p K (fun o => subsemiringDep.algebraicIndependentEqZero j (wittVector_60 p y ξ m e o)) E.P).coeff (j + 1))

def elimPderiv_4 (E : MvPolynomialWittVectorDegJacData p K Φ g y ξ) (m : ℕ) : ℕ → mvPolynomialWittVector_2 R s m :=
  stepTerminationBy (elimPderiv_3 p E m)

theorem elimPderivIdentity_2 (E : MvPolynomialWittVectorDegJacData p K Φ g y ξ) (m : ℕ) (e e' : ℕ → mvPolynomialWittVector_2 R s m) (j : ℕ)
    (h : ∀ k < j, e k = e' k) : elimPderiv_3 p E m e j = elimPderiv_3 p E m e' j := by
  unfold elimPderiv_3
  have ht : (fun o => subsemiringDep.algebraicIndependentEqZero j (wittVector_60 p y ξ m e o)) = fun o => subsemiringDep.algebraicIndependentEqZero j (wittVector_60 p y ξ m e' o) :=
    funext (subsemiringDepIdentity_3 p y ξ h)
  rw [ht]
  rfl

theorem elimPderivIdentity (E : MvPolynomialWittVectorDegJacData p K Φ g y ξ) (m j : ℕ) :
    elimPderiv_4 p E m j = elimPderiv_3 p E m (elimPderiv_4 p E m) j :=
  stepIdentity_26 _ (elimPderivIdentity_2 p E m) j

theorem evalMemPow_2 (hW : CharPMonotoneCondition p) (hT : MvPolynomialMonotoneCondition) [CharP R p] (E : MvPolynomialWittVectorDegJacData p K Φ g y ξ)
    {α : ℕ} (hα : 8 * g ≤ α) (hg : 0 < g) {m : ℕ} (Ψ : MulCompatibleAddSubgroups (mvPolynomialWittVector_2 R s m)) (monotoneInProof_93 : Monotone Ψ.F)
    (hC : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (hX : ∀ v : Fin s × Fin m, X v ∈
      Ψ.F ((α * ((v.2 : ℕ) + 1) - arithmeticSubmoduleMatrix_9 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (e : ℕ → mvPolynomialWittVector_2 R s m) {j : ℕ} (hj : j < m)
    (he : ∀ k < j, e k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (wittVector_22 p K (fun o => subsemiringDep.algebraicIndependentEqZero j (wittVector_60 p y ξ m e o)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  obtain ⟨⟨Ψ₁, hWittVector_23, toAffineInProof_6⟩, hI₁, redInProof_15⟩ := hW (mvPolynomialWittVector_2 R s m) Ψ α (j + 1) monotoneInProof_93
  obtain ⟨⟨matrixMvPolynomial_41, hMonicIdentity_2, algebraMapInProof_171⟩, hI₀, -⟩ := hW (mvPolynomialWittVector_2 R s m) Ψ 0 (j + 1) monotoneInProof_93
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have hWittVector_7 : ∀ (γ : ℤ) w, AnalyticAtCondition Ψ γ (j + 1) w → w ∈ Ψ₁.F γ := fun γ w h => (toAffineInProof_6 γ w).2 (hI₁ γ w h).1
  have hWittVector_6 : ∀ (γ : ℤ) w, AnalyticAtCondition Ψ γ (j + 1) w → w ∈ matrixMvPolynomial_41.F γ := fun γ w h => (algebraMapInProof_171 γ w).2 (hI₀ γ w h).1
  have shift : ∀ (γ : ℤ) w, AnalyticAtCondition Ψ γ (j + 1) w → w.coeff 0 = 0 → w ∈ Ψ₁.F (γ - α) :=
    fun γ w h h0 => (toAffineInProof_6 _ w).2 ((hI₁ γ w h).2 h0)
  have hAddIdentity_36 : ∀ (γ : ℤ) w, w ∈ matrixMvPolynomial_41.F γ → AnalyticAtCondition Ψ γ (j + 1) w := fun γ w h k hk => by
    simpa using (algebraMapInProof_171 γ w).1 h k hk
  have hWittVectorEqBy_3 : ∀ (γ : ℤ) (t : mvPolynomialWittVector_2 R s m), t ∈ Ψ.F γ →
      AnalyticAtCondition Ψ γ (j + 1) (WittVector.teichmuller p t) := by
    intro γ t ht k _
    rcases k with _ | k
    · simpa using ht
    · simp
  have hcst : ∀ r : WittVector p K, AnalyticAtCondition Ψ 0 (j + 1) (coeffEqSupport p K (mvPolynomialWittVector_2 R s m) r) := by
    intro r k _
    rw [zero_mul, coeffEqSupport, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    have hr : algebraMap K R (r.coeff k) ∈ Φ.F 0 := by
      rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
    simpa using hC 0 _ hr
  have hc₁ : ∀ r, coeffEqSupport p K (mvPolynomialWittVector_2 R s m) r ∈ Ψ₁.F 0 := fun r => hWittVector_7 0 _ (hcst r)
  have hc₀ : ∀ r, coeffEqSupport p K (mvPolynomialWittVector_2 R s m) r ∈ matrixMvPolynomial_41.F 0 := fun r => hWittVector_6 0 _ (hcst r)
  obtain ⟨a, ha⟩ : ∃ a : Option (Fin s) → WittVector p (mvPolynomialWittVector_2 R s m),
      ∀ o, a o = WittVector.teichmuller p (C (o.elim y ξ)) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Option (Fin s) → WittVector p (mvPolynomialWittVector_2 R s m), ∀ o,
      h o = WittVector.mk p fun k => if k = 0 then 0 else (subsemiringDep.algebraicIndependentEqZero j (wittVector_60 p y ξ m e o)).coeff k :=
    ⟨_, fun _ => rfl⟩
  have hSubsemiringDepEqAdd : ∀ o, subsemiringDep.algebraicIndependentEqZero j (wittVector_60 p y ξ m e o) = a o + h o := by
    intro o
    refine WittVector.ext fun k => ?_
    rw [WittVector.coeff_add_of_disjoint k (a o) (h o) ?_]
    · rcases k with _ | k
      · simp [ha, hh, subsemiringDepEqCoeff, wittVectorEqElim_2]
      · simp [ha, hh]
    · intro n
      rcases n with _ | n
      · right; simp [hh]
      · left; simp [ha]
  have hcomapImpl : ∀ o : Option (Fin s), C (o.elim y ξ) ∈ Ψ.F ((1 : ℕ) : ℤ) := by
    rintro (_ | i)
    · exact hC 1 y E.mem.1
    · exact hC 1 (ξ i) (E.mem.2.1 i)
  have ha₁ : ∀ o, a o ∈ Ψ₁.F ((1 : ℕ) : ℤ) := fun o => by
    rw [ha]; exact hWittVector_7 _ _ (hWittVectorEqBy_3 _ _ (hcomapImpl o))
  have ha₀ : ∀ o, a o ∈ matrixMvPolynomial_41.F ((1 : ℕ) : ℤ) := fun o => by
    rw [ha]; exact hWittVector_6 _ _ (hWittVectorEqBy_3 _ _ (hcomapImpl o))
  have varsX : ∀ (i : Fin s) (n : ℕ) (hn : n < m), (X (i, ⟨n, hn⟩) : mvPolynomialWittVector_2 R s m) ∈
      Ψ.F ((α * (n + 1) - 3 * g : ℤ) * (p : ℤ) ^ (n + 1)) := by
    intro i n hn
    have hx := hX (i, ⟨n, hn⟩)
    dsimp only at hx
    refine monotoneInProof_93 (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)) hx
    have : (3 * g : ℤ) ≤ (arithmeticSubmoduleMatrix_9 g E.i₀ i : ℤ) := by
      unfold arithmeticSubmoduleMatrix_9; split_ifs <;> push_cast <;> omega
    linarith
  have hh₁ : ∀ o, h o ∈ Ψ₁.F (-((3 * g : ℕ) : ℤ)) := by
    intro o
    refine (toAffineInProof_6 _ _).2 fun k _ => ?_
    rw [hh]
    simp only [WittVector.coeff_mk]
    split_ifs with hk0Impl
    · exact zero_mem _
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      rw [subsemiringDepEqCoeff]
      split_ifs with hnj
      · have hnm : n < m := by omega
        rcases o with _ | i
        · rw [wittVectorIdentity_148           p y ξ e hnm]
          convert he n (by omega) using 2
          push_cast; ring
        · rw [wittVectorIdentity_164           p y ξ e i hnm]
          convert varsX i n hnm using 2
          push_cast; ring
      · exact zero_mem _
  set c := coeffEqSupport p K (mvPolynomialWittVector_2 R s m) with submoduleInProof_696
  have hIsIntegral : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  have hValueEqZero_21 : (1 : ℤ) ≤ g := by exact_mod_cast hg
  have hg1 : ((g - 1 : ℕ) : ℤ) = g - 1 := by omega
  have hPowEqAddMem : ((1 * (g - 1) : ℕ) : ℤ) = g - 1 := by omega
  have h3g : ((3 * g : ℕ) : ℤ) = 3 * g := by push_cast; ring
  have hdegImpl : E.P.totalDegree ≤ g - 1 := by have := E.deg; omega
  obtain ⟨-, hrem⟩ := hT (WittVector p K) (WittVector p (mvPolynomialWittVector_2 R s m)) (Option (Fin s)) c Ψ₁ 1 (3 * g)
    (g - 1) a h E.P hWittVector_23 hc₁ (fun o => ⟨ha₁ o, hh₁ o⟩) hdegImpl
  have hTotalDegreeLeSub : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g - 1 →
      eval₂ c a Q ∈ matrixMvPolynomial_41.F ((g - 1 : ℕ) : ℤ) := by
    intro Q hQ
    have h1 := (hT (WittVector p K) (WittVector p (mvPolynomialWittVector_2 R s m)) (Option (Fin s)) c matrixMvPolynomial_41 1 0 (g - 1) a 0 Q
      hMonicIdentity_2 hc₀ (fun o => ⟨ha₀ o, by simp⟩) hQ).1
    rwa [one_mul] at h1
  have hP0 : (eval₂ c a E.P).coeff 0 = 0 := by
    have h1 := wittVectorIdentity_38 p (IsScalarTower.toAlgHom K R (mvPolynomialWittVector_2 R s m)) a (fun o => o.elim y ξ)
      (fun o => by rw [ha]; simp [MvPolynomial.algebraMap_eq]) E.P
    rw [E.zero, map_zero] at h1
    exact h1
  have hPa : eval₂ c a E.P ∈ Ψ₁.F (((g - 1 : ℕ) : ℤ) - α) :=
    shift _ _ (hAddIdentity_36 _ _ (hTotalDegreeLeSub E.P hdegImpl)) hP0
  obtain ⟨tt, httImpl⟩ : ∃ tt : Option (Fin s) → WittVector p (mvPolynomialWittVector_2 R s m), ∀ o,
      tt o = WittVector.teichmuller p ((eval₂ c a (pderiv o E.P)).coeff 0) := ⟨_, fun _ => rfl⟩
  have hXDistinct : ∀ o, (pderiv o E.P).totalDegree ≤ g - 1 := fun o =>
    (pderivEqZero o E.P).trans hdegImpl
  have hAddIdentity_45 : ∀ o, AnalyticAtCondition Ψ ((g - 1 : ℕ) : ℤ) (j + 1) (tt o) := fun o => by
    rw [httImpl]; exact hWittVectorEqBy_3 _ _ (by simpa using hAddIdentity_36 _ _ (hTotalDegreeLeSub _ (hXDistinct o)) 0 (Nat.zero_le _))
  have hd : ∀ o, eval₂ c a (pderiv o E.P) - tt o ∈ Ψ₁.F (((g - 1 : ℕ) : ℤ) - α) := by
    intro o
    refine shift _ _ (hAddIdentity_36 _ _ (sub_mem (hTotalDegreeLeSub _ (hXDistinct o)) (hWittVector_6 _ _ (hAddIdentity_45 o)))) ?_
    show WittVector.constantCoeff (p := p) (eval₂ c a (pderiv o E.P) - tt o) = 0
    rw [map_sub, httImpl]
    exact sub_eq_zero.2 rfl
  obtain ⟨iteratedPreimage, hp1, hp2, hp3, hPowEqZeroLe⟩ : ∃ iteratedPreimage : Bool × Option (Option (Fin s)) → WittVector p (mvPolynomialWittVector_2 R s m),
      iteratedPreimage (false, none) = eval₂ c a E.P ∧
      iteratedPreimage (true, none) = eval₂ c (a + h) E.P - eval₂ c a E.P - ∑ o, eval₂ c a (pderiv o E.P) * h o ∧
      (∀ o, iteratedPreimage (false, some o) = tt o * h o) ∧
      (∀ o, iteratedPreimage (true, some o) = (eval₂ c a (pderiv o E.P) - tt o) * h o) :=
    ⟨fun x => Option.elim x.2
      (cond x.1 (eval₂ c (a + h) E.P - eval₂ c a E.P - ∑ o, eval₂ c a (pderiv o E.P) * h o)
        (eval₂ c a E.P))
      (fun o => cond x.1 ((eval₂ c a (pderiv o E.P) - tt o) * h o) (tt o * h o)),
      rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hsum : eval₂ c (a + h) E.P = ∑ x, iteratedPreimage x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option (fun subringIdentityColIdentity => iteratedPreimage (true, subringIdentityColIdentity)),
      Fintype.sum_option (fun subringIdentityColIdentity => iteratedPreimage (false, subringIdentityColIdentity)), hp1, hp2]
    simp only [hp3, hPowEqZeroLe]
    have e1 : ∑ o, eval₂ c a (pderiv o E.P) * h o =
        ∑ o, tt o * h o + ∑ o, (eval₂ c a (pderiv o E.P) - tt o) * h o := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => by ring
    linear_combination e1
  have hball : ∀ x ∈ (Finset.univ : Finset (Bool × Option (Option (Fin s)))),
      CoeffCondition_6 p Ψ α (-(2 * g : ℤ)) (j + 1) (iteratedPreimage x) := by
    rintro ⟨_ | _, _ | o⟩ _
    · rw [hp1]; exact (toAffineInProof_6 _ _).1 (hWittVector_23 (by linarith) hPa)
    · rw [hp3]
      exact (toAffineInProof_6 _ _).1 (hWittVector_23 (by linarith) (Ψ₁.mul (hWittVector_7 _ _ (hAddIdentity_45 o)) (hh₁ o)))
    · rw [hp2]; exact (toAffineInProof_6 _ _).1 (hWittVector_23 (by linarith) hrem)
    · rw [hPowEqZeroLe]; exact (toAffineInProof_6 _ _).1 (hWittVector_23 (by linarith) (Ψ₁.mul (hd o) (hh₁ o)))
  have hcar := redInProof_15 (-(2 * g : ℤ)) _ Finset.univ iteratedPreimage hball (j + 1) (by omega) le_rfl
  have subMembership : ∀ (γ : ℤ) w, w ∈ Ψ₁.F γ → γ ≤ -(4 * g : ℤ) - 1 →
      w.coeff (j + 1) ∈ Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
    intro γ w hw hγ
    refine monotoneInProof_93 (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)) ((toAffineInProof_6 γ w).1 hw (j + 1) le_rfl)
    push_cast; linarith
  have hcoefImpl : ∀ x, (iteratedPreimage x).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rintro ⟨_ | _, _ | o⟩
    · rw [hp1]; exact subMembership _ _ hPa (by linarith)
    · rw [hp3, httImpl, WittVectorDegrees.wittVectorEqCoeff]
      simp [hh, subsemiringDepEqCoeff]
    · rw [hp2]; exact subMembership _ _ hrem (by linarith)
    · rw [hPowEqZeroLe]; exact subMembership _ _ (Ψ₁.mul (hd o) (hh₁ o)) (by linarith)
  have hle : ((-(2 * g : ℤ)) - α + α * ((j + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (j + 1) ≤
      (α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1) :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith) (pow_nonneg hp _)
  have hIteratedPreimageMembership : (∑ x, iteratedPreimage x).coeff (j + 1) - ∑ x, (iteratedPreimage x).coeff (j + 1) + ∑ x, (iteratedPreimage x).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) :=
    add_mem (monotoneInProof_93 hle hcar) (sum_mem fun x _ => hcoefImpl x)
  rw [sub_add_cancel] at hIteratedPreimageMembership
  show (eval₂ c (fun o => subsemiringDep.algebraicIndependentEqZero j (wittVector_60 p y ξ m e o)) E.P).coeff (j + 1) ∈ _
  rw [show (fun o => subsemiringDep.algebraicIndependentEqZero j (wittVector_60 p y ξ m e o)) = a + h from funext hSubsemiringDepEqAdd, hsum]
  exact hIteratedPreimageMembership

theorem elimPderivMemPow (hW : CharPMonotoneCondition p) (hT : MvPolynomialMonotoneCondition) [CharP R p] (E : MvPolynomialWittVectorDegJacData p K Φ g y ξ)
    (hg : 0 < g) {α : ℕ} (hα : 8 * g ≤ α) {m : ℕ} (Ψ : MulCompatibleAddSubgroups (mvPolynomialWittVector_2 R s m)) (monotoneInProof_93 : Monotone Ψ.F)
    (hC : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (hX : ∀ v : Fin s × Fin m, X v ∈
      Ψ.F ((α * ((v.2 : ℕ) + 1) - arithmeticSubmoduleMatrix_9 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (j : ℕ) (hj : j < m) :
    C (E.M' ^ p ^ (j + 1)) * elimPderiv_4 p E m j ∈
      Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have hc0 : ∀ r, ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) r ∈ Φ.F 0 := by
    intro r
    rw [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ Φ.one
  have hptImpl : ∀ o : Option (Fin s), o.elim y ξ ∈ Φ.F 1 := by
    rintro (_ | i)
    exacts [E.mem.1, E.mem.2.1 i]
  have hdegImpl : E.P.totalDegree ≤ g - 1 := by have := E.deg; omega
  have hNatDegreeLeN : ∀ o, evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P) ∈ Φ.F (g - 1) :=
    fun o => evalMembership_18 Φ _ hc0 _ hptImpl ((pderivEqZero o E.P).trans hdegImpl)
  have hg' : 1 + (g - 1) = g := by omega
  have hM : E.M ∈ Φ.F g := by
    have := Φ.mul E.mem.2.2.1 (hNatDegreeLeN (some E.i₀))
    rw [hg'] at this
    exact neg_mem this
  have hMulEqOne_2 : E.M * E.M' = 1 := by
    simp only [MvPolynomialWittVectorDegJacData.M, MvPolynomialWittVectorDegJacData.M']
    linear_combination
      (E.u' * evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P)) * E.hu + E.hu'
  have he : ∀ k < j, elimPderiv_4 p E m k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1)) := by
    intro k hk
    have h3 := Ψ.mul (hC _ _ (powMemSpace Φ hM (p ^ (k + 1)))) (ih k hk (by omega))
    rw [← mul_assoc, ← map_mul, ← mul_pow, hMulEqOne_2, one_pow, map_one, one_mul] at h3
    refine monotoneInProof_93 (le_of_eq ?_) h3
    push_cast; ring
  have hr := evalMemPow_2 p hW hT E hα hg Ψ monotoneInProof_93 hC hX (elimPderiv_4 p E m) hj he
  have hkeyImpl : E.M' ^ p ^ (j + 1) * E.u ^ p ^ (j + 1) = (-E.u') ^ p ^ (j + 1) := by
    rw [← mul_pow]
    congr 1
    simp only [MvPolynomialWittVectorDegJacData.M']
    linear_combination (-E.u') * E.hu
  rw [elimPderivIdentity, elimPderiv_3, ← mul_assoc, mul_neg, ← map_mul, hkeyImpl,
    mul_add (-C ((-E.u') ^ p ^ (j + 1))), Finset.mul_sum]
  refine add_mem (sum_mem fun i _ => ?_) ?_
  · rw [wittVectorIdentity_164 p y ξ _ i hj, neg_mul, ← mul_assoc, ← map_mul, ← mul_pow]
    refine neg_mem ?_
    have hx := hX (i, ⟨j, hj⟩)
    dsimp only at hx
    by_cases hi : i = E.i₀
    · have h1 : -E.u' * evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) = -1 := by
        rw [hi, neg_mul, E.hu']
      rw [h1]
      have hr4 : arithmeticSubmoduleMatrix_9 g E.i₀ i = 4 * g := by simp [arithmeticSubmoduleMatrix_9, hi]
      rw [hr4] at hx
      refine monotoneInProof_93 (le_of_eq ?_) (Ψ.mul (hC _ _ (powMemSpace Φ (neg_mem Φ.one) (p ^ (j + 1)))) hx)
      push_cast; ring
    · have h1 : -E.u' * evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) ∈ Φ.F g := by
        have := Φ.mul (neg_mem E.mem.2.2.2) (hNatDegreeLeN (some i))
        rwa [hg'] at this
      have hBaseIdentity_7 : arithmeticSubmoduleMatrix_9 g E.i₀ i = 8 * g := by simp [arithmeticSubmoduleMatrix_9, hi]
      rw [hBaseIdentity_7] at hx
      refine monotoneInProof_93 ?_ (Ψ.mul (hC _ _ (powMemSpace Φ h1 (p ^ (j + 1)))) hx)
      push_cast
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ g by positivity) (pow_nonneg hp (j + 1))]
  · rw [neg_mul]
    refine neg_mem (monotoneInProof_93 (le_of_eq ?_)
      (Ψ.mul (hC _ _ (powMemSpace Φ (neg_mem E.mem.2.2.2) (p ^ (j + 1)))) hr))
    push_cast; ring

theorem coeffEqEval_13 [CharP K p] (hL : CharPWittVectorCondition p) (E : MvPolynomialWittVectorDegJacData p K Φ g y ξ) {m : ℕ} {A : Type}
    [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hrel : ∀ j ≤ m, (wittVector_22 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0)
    (j : ℕ) (hj : j < m) :
    Y.coeff (j + 1) = eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (elimPderiv_4 p E m j) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨φ, hφ⟩ : ∃ φ : mvPolynomialWittVector_2 R s m →+* A,
      φ = eval₂Hom f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) := ⟨_, rfl⟩
  have hEqInProof_44 : ∀ Q, eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) Q = φ Q := by
    intro Q; rw [hφ, coe_eval₂Hom]
  have hPolynomialEqEval : ∀ r, φ (C r) = f r := fun r => by rw [← hEqInProof_44, eval₂_C]; rfl
  have hMvPolynomialEqMkQ : ∀ v, φ (X v) = (x v.1).coeff ((v.2 : ℕ) + 1) := fun v => by rw [← hEqInProof_44, eval₂_X]
  have hmapImpl : ∀ w : WittVector p K, WittVector.map φ (coeffEqSupport p K (mvPolynomialWittVector_2 R s m) w) = coeffEqSupport p K A w := by
    intro w; refine WittVector.ext fun n => ?_
    rw [coeffEqSupport, coeffEqSupport, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      MvPolynomial.algebraMap_apply, hPolynomialEqEval, AlgHom.commutes]
  have hb0Impl : ∀ o : Option (Fin s), (o.elim Y x).coeff 0 = f (o.elim y ξ) := by
    rintro (_ | i)
    exacts [hY, hx i]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hagreeImpl : ∀ o, subsemiringDep.algebraicIndependentEqZero j (o.elim Y x) =
      WittVector.map φ (subsemiringDep.algebraicIndependentEqZero j (wittVector_60 p y ξ m (elimPderiv_4 p E m) o)) := by
    intro o; refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff, subsemiringDepEqCoeff, subsemiringDepEqCoeff]
    split_ifs with hn
    · rcases n with _ | n
      · rw [wittVectorEqElim_2, hPolynomialEqEval, hb0Impl]
      · have hnm : n < m := by omega
        rcases o with _ | i
        · rw [wittVectorIdentity_148           p y ξ _ hnm, ← hEqInProof_44]
          exact ih n (by omega) hnm
        · rw [wittVectorIdentity_164           p y ξ _ i hnm, hMvPolynomialEqMkQ]
          rfl
    · rw [map_zero]
  have hlinImpl := hL (WittVector p K) A (Option (Fin s)) (coeffEqSupport p K A) (fun o => o.elim Y x) E.P j
  beta_reduce at hlinImpl
  rw [show (eval₂ (coeffEqSupport p K A) (fun o => o.elim Y x) E.P).coeff (j + 1) = 0 from hrel (j + 1) hj] at hlinImpl
  have htrImpl : eval₂ (coeffEqSupport p K A) (fun o => subsemiringDep.algebraicIndependentEqZero j (o.elim Y x)) E.P = WittVector.map φ
      (eval₂ (coeffEqSupport p K (mvPolynomialWittVector_2 R s m)) (fun o => subsemiringDep.algebraicIndependentEqZero j (wittVector_60 p y ξ m (elimPderiv_4 p E m) o)) E.P) := by
    rw [eval₂_comp_left]
    congr 1
    · exact (RingHom.ext hmapImpl).symm
    · funext o; exact hagreeImpl o
  have hlev : ∀ o, (eval₂ (coeffEqSupport p K A) (fun o => o.elim Y x) (pderiv o E.P)).coeff 0 =
      f (evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)) := fun o =>
    wittVectorIdentity_38 p f _ _ hb0Impl _
  rw [htrImpl, WittVector.map_coeff, Fintype.sum_option] at hlinImpl
  simp only [hlev, Option.elim_none, Option.elim_some] at hlinImpl
  have hq : (f E.u * f (evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none E.P))) ^
      p ^ (j + 1) = 1 := by
    rw [← map_mul, E.hu, map_one, one_pow]
  rw [elimPderivIdentity, elimPderiv_3, hEqInProof_44]
  unfold wittVector_22
  simp only [map_mul, map_neg, map_add, map_sum, map_pow, hPolynomialEqEval]
  simp only [wittVectorIdentity_164 p y ξ _ _ hj, hMvPolynomialEqMkQ]
  linear_combination (-(f E.u) ^ p ^ (j + 1)) * hlinImpl + (-Y.coeff (j + 1)) * hq

end Witt

end ArithmeticSubmoduleMatrixCondition_3

open MvPolynomial ArithmeticSubmoduleMatrixCondition_3 in
theorem primeCharP_17 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], MonotoneConditionCondition_5 p K := by
  intro p _ K _ _ hW hT hL hC s g H m R _ _ Φ y ξ E hg
  refine ⟨fun j => elimPderiv_4 p E m j, fun α hα j => ?_, fun A _ _ f Y x hY hx hrel j =>
    coeffEqEval_13 p hL E f Y x hY hx hrel j j.2⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b
    refine ⟨fun _ => Subsingleton.elim _ _, ?_⟩
    convert zero_mem (Φ.F _) using 2
  have : CharP R p := charP_of_injective_algebraMap (algebraMap K R).injective p
  obtain ⟨Ψ, monotoneInProof_93, hΨ, naturalInProof_62, finiteIndexInProof_28⟩ := hC s H m g α R Φ E.i₀
  exact (hΨ _ _).1 (elimPderivMemPow p hW hT E hg hα Ψ monotoneInProof_93 naturalInProof_62 finiteIndexInProof_28 j j.2)

end Arithmetic.WittVectorMethod.CharPAuxiliary
