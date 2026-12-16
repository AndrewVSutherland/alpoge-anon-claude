import P.ArithmeticVariants.ExplicitTowerBounds.TowerConditionTowerCondition2
import P.TranscendenceValuations.ProjectiveEndomorphisms.Den

set_option autoImplicit false

noncomputable section
namespace ProjectiveLineDynamics.SchemeSettingImpl
open NumberField Height MvPolynomial Module Filter Arithmetic.V Arithmetic.PointsImpl
open Arithmetic.V.EffectiveForm (Bounded Exceptional matrixDet_3)

theorem atTopBoundedDegree {σ : Type} (H : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, Bounded g H := by
  filter_upwards [eventually_ge_atTop H.totalDegree,
    eventually_ge_atTop (∑ a ∈ H.support, (H.coeff a).natAbs)] with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

theorem mvPolynomialBoundedDegree (σ : Type) [Finite σ] (e : ℕ) : {H : MvPolynomial σ ℤ | Bounded e H}.Finite := by
  classical
  let mon : (σ → Fin (e + 1)) → σ →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have hmonImpl : ∀ H : MvPolynomial σ ℤ, Bounded e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩, Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial σ ℤ, Bounded e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e := fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine Set.Finite.of_injOn (f := fun H v => H.coeff (mon v))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H hH v _ => ?_)
    (fun H hH H' hHImpl h => ?_) (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · have := hcoeff H hH (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := hmonImpl H hH a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := hmonImpl H' hHImpl a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

theorem aevalEqZero_82 (σ : Type) [Finite σ] (e : ℕ) : ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧
    ∀ (F : Type) [Field F] (x : σ → F), Exceptional e x → aeval x H = 0 := by
  classical
  refine ⟨∏ H ∈ (mvPolynomialBoundedDegree σ e).toFinset.erase 0, H, Finset.prod_ne_zero_iff.2 fun H hH => Finset.ne_of_mem_erase hH,
    ?_⟩
  rintro F _ x ⟨H, h0, hb, hx⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h0, (Set.Finite.mem_toFinset _).2 hb⟩) hx

variable {m : ℕ}

def valuationIdentity_4 (m : ℕ) : Fin (m + 3) → MvPolynomial (Fin m ⊕ Empty) ℤ :=
  Fin.cons 0 (Fin.cons 0 (Fin.cons 1 fun k => X (.inl k)))

theorem matrixIdentityEqOne_2 : valuationIdentity_4 m 0 = 0 := rfl
theorem valuationIdentityEqZero_14 : valuationIdentity_4 m 1 = 0 := rfl
theorem valuationIdentityEqOne_5 : valuationIdentity_4 m 2 = 1 := rfl
theorem valuationIdentityEqInl (k : Fin m) : valuationIdentity_4 m (vEqAlgebraicIndependent k) = X (.inl k) := rfl

theorem schemeSetting_5 {P : Fin (m + 3) → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h : ∀ k, P (vEqAlgebraicIndependent k)) (j : Fin (m + 3)) :
    P j := Fin.cases h0 (Fin.cases h1 (Fin.cases h2 h)) j

theorem strictMonoInProof_5 : StrictMono (vEqAlgebraicIndependent (m := m)) := fun _ _ h => by simpa [vEqAlgebraicIndependent] using h

theorem pderivIdentity_23 (s : Fin m) (j : Fin (m + 3)) :
    pderiv (.inl s) (valuationIdentity_4 m j) = if j = vEqAlgebraicIndependent s then 1 else 0 := by
  have h2 : (2 : Fin (m + 3)) ≠ vEqAlgebraicIndependent s := fun h => by
    have := congrArg Fin.val h
    rw [Fin.val_two] at this
    simp [vEqAlgebraicIndependent] at this
  have h0 : (0 : Fin (m + 3)) ≠ vEqAlgebraicIndependent s := (Fin.succ_ne_zero s.succ.succ).symm
  induction j using schemeSetting_5 with
  | h0 => rw [if_neg h0, matrixIdentityEqOne_2, map_zero]
  | h1 => rw [if_neg (oneStrictBound_24 s).ne, valuationIdentityEqZero_14, map_zero]
  | h2 => rw [if_neg h2, valuationIdentityEqOne_5, pderiv_one]
  | h k =>
    rw [valuationIdentityEqInl]
    by_cases hk : k = s
    · rw [hk, pderiv_X_self, if_pos rfl]
    · rw [pderiv_X_of_ne (Sum.inl_injective.ne hk), if_neg (strictMonoInProof_5.injective.ne hk)]

def valuationIdentity_5 (F : Type) [Field F] (s : Fin m) (q : Fin m × Fin (m + 3)) : F :=
  (if vEqAlgebraicIndependent q.1 = vEqAlgebraicIndependent s then 1 else 0) - if q.2 = vEqAlgebraicIndependent s then 1 else 0

theorem valuationIdentityEqProd {F : Type} [Field F] (u : Fin m × Fin (m + 3) → F) (p : Fin m → Fin (m + 3))
    (hp : ∀ k, p k < vEqAlgebraicIndependent k) : matrixDet_3 u (valuationIdentity_5 F) (fun k => (k, p k)) = (∏ k, u (k, p k))⁻¹ := by
  rw [matrixDet_3, Matrix.det_of_upperTriangular, ← Finset.prod_inv_distrib]
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [Matrix.of_apply, valuationIdentity_5, if_pos rfl, if_neg (hp k).ne, sub_zero, one_div]
  · intro s t h
    have h' : vEqAlgebraicIndependent t < vEqAlgebraicIndependent s := strictMonoInProof_5 h
    rw [Matrix.of_apply, valuationIdentity_5, if_neg h'.ne, if_neg ((hp t).trans h').ne, sub_zero, zero_div]

theorem hcardEventuallyGeAtTop {E : ℕ → ℕ} (hQ : MvPolynomialCardCondition_8 E) (m : ℕ) : MvPolynomialNumberFieldCondition_3 m := by
  obtain ⟨g, ⟨hcard, hg⟩, hb, hb1⟩ := (((eventually_ge_atTop
    (Fintype.card (Fin m ⊕ Empty) + Fintype.card (Fin m × Fin (m + 3)))).and (eventually_ge_atTop (2 * m))).and
    ((eventually_all.2 fun q : Fin m × Fin (m + 3) => atTopBoundedDegree (valuationIdentity_4 m (vEqAlgebraicIndependent q.1) - valuationIdentity_4 m q.2)).and
      (atTopBoundedDegree (1 : MvPolynomial (Fin m ⊕ Empty) ℤ)))).exists
  obtain ⟨H, hH0, hH⟩ := aevalEqZero_82 (Fin m) (E g)
  refine ⟨H, E g, hH0, fun F _ _ z z0 z1Impl z2Impl hz a b ha hb' => ?_⟩
  have hptImpl : ∀ j, aeval (Sum.elim (fun k => z (vEqAlgebraicIndependent k)) fun e : Empty => e.elim) (valuationIdentity_4 m j) = z j := fun j => by
    induction j using schemeSetting_5 with
    | h0 => rw [z0, matrixIdentityEqOne_2, map_zero]
    | h1 => rw [z1Impl, valuationIdentityEqZero_14, map_zero]
    | h2 => rw [z2Impl, valuationIdentityEqOne_5, map_one]
    | h k => rw [valuationIdentityEqInl, aeval_X, Sum.elim_inl]
  have hQ' := hQ g (Fin m) Empty (Fin m × Fin (m + 3)) (fun e => e.elim)
    (fun q => valuationIdentity_4 m (vEqAlgebraicIndependent q.1) - valuationIdentity_4 m q.2) (fun _ => 1) hcard (fun e => e.elim) (fun q => ⟨hb q, hb1⟩)
    F (Sum.elim (fun k => z (vEqAlgebraicIndependent k)) fun e => e.elim)
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun e => e.elim) (fun q => z (vEqAlgebraicIndependent q.1) - z q.2) (valuationIdentity_5 F)
    ⟨fun e => e.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => rfl, fun s e => e.elim⟩
    (fun q => by simp [hptImpl])
    (fun s q => by simp [valuationIdentity_5, Fintype.sum_sum_type, pderivIdentity_23, apply_ite (aeval _)])
  have hInrEqEval := fun v => valuationIdentityEqProd (fun q => z (vEqAlgebraicIndependent q.1) - z q.2) (a v) fun k => (ha v k).1
  have hJb := fun w => valuationIdentityEqProd (fun q => z (vEqAlgebraicIndependent q.1) - z q.2) (b w) fun k => (hb' w k).1
  have h := hQ'.resolve_left (fun h => hz (hH F _ h)) (fun v k => (k, a v k)) (fun w k => (k, b w k))
    (fun v => by rw [hInrEqEval]; exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (ha v k).2))
    (fun w => by rw [hJb]; exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (hb' w k).2))
  simp only [infinitePlaceMult, hInrEqEval, hJb, Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero] at h
  have hε : 1 / ((g : ℝ) + 1) ≤ 1 / (2 * m + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hg)
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add
    (mul_le_mul_of_nonneg_right hε (Finset.sum_nonneg fun k _ => zero_le_logHeight₁ _)) le_rfl))
  rw [infinitePlaceMult_7]
  congr!

end ProjectiveLineDynamics.SchemeSettingImpl
