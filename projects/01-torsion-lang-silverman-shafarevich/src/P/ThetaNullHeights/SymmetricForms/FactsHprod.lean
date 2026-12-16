module
public import P.ThetaNullHeights.SymmetricForms.MvPolynomialIsHomogeneousCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.EffectiveHeightBounds.WittVectorHeights.HeightEqFinrank

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftBelowConditionCondition
open MvPolynomial Arithmetic.V.EffectiveForm NumberField Height Module Fintype

theorem mvPolynomialIdentity_9 {K ι : Type} [Field K] [CharZero K] [Fintype ι] (D : Derivation ℚ K K) (w : ι → K)
    (P : MvPolynomial ι ℤ) : D (aeval w P) = ∑ j, aeval w (pderiv j P) * D (w j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : aeval w (C a : MvPolynomial ι ℤ) = algebraMap ℚ K a := by simp
    simp [this, Derivation.map_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, Pi.single_apply, map_add,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp [mul_comm, mul_left_comm, add_comm]

theorem isWeightedHomogeneousGtSingle {ι : Type} (β : ι → Unit) {ρ : MvPolynomial ι ℤ} {k : ℕ}
    (h : ρ.IsHomogeneous k) : ρ.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) (fun _ => k) := by
  intro d hd
  have h1 : (Finsupp.weight (1 : ι → ℕ)) d = k := h hd
  funext u
  rw [← h1, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Subsingleton.elim (β i) u]

theorem isHomogeneousInProof_72 {ι : Type} (β : ι → Unit) {H : MvPolynomial ι ℤ} {k : Unit → ℕ}
    (h : H.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) : H.IsHomogeneous (k ()) := by
  intro d hd
  have h1 := congrFun (h hd) ()
  rw [← h1, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Subsingleton.elim (β i) ()]

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem algOfSize {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, hvImpl⟩ := hx
  exact ⟨H, h0, boundedDegree h hb, hvImpl⟩

theorem algebraMapIdentity_616 {τ θ L L' : Type} [Fintype τ] [DecidableEq τ] [Field L] [Field L'] [Algebra L L']
    (x : θ → L') (v : τ → θ → L') (u : Option τ → θ → L) (c : τ → L)
    (h1 : ∀ t j, v t j = algebraMap L L' (u (some t) j))
    (h2 : ∀ j, x j = algebraMap L L' (u none j + ∑ t, c t * u (some t) j)) (I : Option τ → θ) :
    algebraicIndependentIdentity x v I = algebraMap L L' (Matrix.of fun s t => u s (I t)).det := by
  classical
  let N : Matrix (Option τ) (Option τ) L := Matrix.of fun s t => u s (I t)
  have hM : (Matrix.of fun s t : Option τ => s.elim x v (I t)) =
      (algebraMap L L').mapMatrix (N.updateRow none (∑ k, (Option.elim k 1 c) • N k)) := by
    ext s t
    cases s with
    | none => simp [N, h2, Fintype.sum_option, Matrix.updateRow_self, Finset.sum_apply]
    | some t' => simp [N, h1, Matrix.updateRow_ne]
  rw [algebraicIndependentIdentity, hM, ← RingHom.map_det, Matrix.det_updateRow_sum]
  simp [N]

theorem factsHprod (hH : InjectiveMvPolynomialCondition) (hD : MvPolynomialIsHomogeneousCondition_53) : LiftBelowConditionCondition := by
  classical
  intro G G' hL hT hS s θ _ E _ L L' _ _ _ _ _ w a₀ T aevalEqPolynomial y v hdegImpl hgen
  have hG : ValuationCondition G := hL.1
  have hCompInProof_10 : SizeCalculus.SubmoduleColIdentityCondition G := hT.1.1.2.2.2.2.2.2.1
  have valuationCondition_92 : SizeCalculus.MvPolynomialAlgOfSizeCondition G := hT.1.1.2.2.2.2.2.2.2.2.1
  set x : θ → L' := algebraMap L L' ∘ y with hx
  have hinj : Function.Injective (algebraMap L L') := (algebraMap L L').injective
  have halg : ∀ (ι : Type) (z : ι → L) (q : MvPolynomial ι ℤ),
      aeval (algebraMap L L' ∘ z) q = algebraMap L L' (aeval z q) := fun _ z q => aeval_algebraMap_apply L' z q
  have spec : ∀ f : MvPolynomial (θ ⊕ E.τ × θ) ℤ, aeval (Sum.elim w fun q => aevalEqPolynomial q.1 (w q.2)) f = 0 →
      aeval (Sum.elim x fun q => v q.1 q.2) f = 0 := hgen.specialisesGtElim
  have hSpecialisesEqBy_6 : Specialises w x := by
    intro f hf
    have := spec (rename Sum.inl f) (by rw [aeval_rename]; simpa using hf)
    rw [aeval_rename] at this
    simpa using this
  have hAevalIdentity_183 : ∀ f : MvPolynomial θ ℤ, aeval w f = 0 → aeval y f = 0 := by
    intro f hf
    apply hinj
    rw [← halg, map_zero]
    exact hSpecialisesEqBy_6 f hf
  have tendstoFilter_6 : ∀ t, w (T t) = E.y t := fun t => congrFun hgen.free t
  have ha₀ : y a₀ = 1 := by
    have := hAevalIdentity_183 (X a₀ - 1) (by simp [hgen.one])
    simpa [sub_eq_zero] using this
  have hInjectiveIdentity_2 : Function.Injective T := by
    have : Function.Injective (w ∘ T) := by rw [hgen.free]; exact E.indep.injective
    exact this.of_comp
  have hVInProof_69 : ∀ t, T t ≠ a₀ := by
    intro t h
    apply E.indep.transcendental t
    rw [← tendstoFilter_6 t, h, hgen.one]
    exact isAlgebraic_one
  let ν : Type := {l : θ // l ≠ a₀ ∧ ∀ t, T t ≠ l}
  let f : Option E.τ ⊕ ν → θ := Sum.elim (fun o => o.elim a₀ T) Subtype.val
  have hfi : Function.Injective f := by
    rintro ((_ | t) | l) ((_ | t') | l') h <;> simp only [f, Sum.elim_inl, Sum.elim_inr, Option.elim] at h
    · rfl
    · exact absurd h.symm (hVInProof_69 t')
    · exact absurd h.symm l'.2.1
    · exact absurd h (hVInProof_69 t)
    · rw [hInjectiveIdentity_2 h]
    · exact absurd h (l'.2.2 t)
    · exact absurd h l.2.1
    · exact absurd h.symm (l.2.2 t')
    · rw [Subtype.ext h]
  have hfsImpl : Function.Surjective f := by
    intro j
    by_cases hj : j = a₀
    · exact ⟨.inl none, hj.symm⟩
    by_cases ht : ∃ t, T t = j
    · obtain ⟨t, rfl⟩ := ht
      exact ⟨.inl (some t), rfl⟩
    · exact ⟨.inr ⟨j, hj, fun t h => ht ⟨t, h⟩⟩, rfl⟩
  let e : Option E.τ ⊕ ν ≃ θ := Equiv.ofBijective f ⟨hfi, hfsImpl⟩
  choose P hPb hP0 hP1 using fun l : ν => hCompInProof_10 E s (w l.1) (hgen.evalEqZero_3.2.2 l.1)
  let c : ν → Option E.τ → θ := fun l o => o.elim l.1 T
  have hwc : ∀ l : ν, (fun o : Option E.τ => o.elim (w l.1) E.y) = w ∘ c l := by
    intro l; funext o; cases o <;> simp [c, tendstoFilter_6]
  have hAlgebraicNumbersDivisibility : ∀ l, aeval (y ∘ c l) (P l) = 0 := by
    intro l
    have := hAevalIdentity_183 (rename (c l) (P l)) (by rw [aeval_rename, ← hwc]; exact hP0 l)
    rwa [aeval_rename] at this

  have hv0Impl : ∀ t, v t a₀ = 0 := by
    intro t
    have := spec (X (.inr (t, a₀))) (by simp [hgen.one])
    simpa using this
  have hvT : ∀ t t', v t (T t') = if t = t' then 1 else 0 := by
    intro t t'
    have := spec (X (.inr (t, T t')) - if t = t' then 1 else 0)
      (by split_ifs with h <;> simp [tendstoFilter_6, hgen.dual, h])
    split_ifs at this ⊢ with h <;> simpa [sub_eq_zero] using this
  have hchain : ∀ (l : ν) t, aeval (x ∘ c l) (pderiv none (P l)) * v t l.1 +
      aeval (x ∘ c l) (pderiv (some t) (P l)) = 0 := by
    intro l t
    have := spec (∑ o, rename (Sum.inl ∘ c l) (pderiv o (P l)) * X (.inr (t, c l o))) (by
      have h0 := mvPolynomialIdentity_9 (aevalEqPolynomial t) (w ∘ c l) (P l)
      rw [← hwc, hP0 l, map_zero] at h0
      simp only [map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_inr]
      refine (Finset.sum_congr rfl fun o _ => ?_).trans h0.symm
      rw [hwc l]
      rfl)
    rw [map_sum, Fintype.sum_option] at this
    simp only [map_mul, aeval_rename, aeval_X, Sum.elim_inr] at this
    have hAevalPderiv : aeval (x ∘ c l) (pderiv none (P l)) * v t l.1 +
        ∑ t', aeval (x ∘ c l) (pderiv (some t') (P l)) * v t (T t') = 0 := this
    simp only [hvT, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at hAevalPderiv
    exact hAevalPderiv

  have hyc : ∀ l : ν, x ∘ c l = algebraMap L L' ∘ (y ∘ c l) := fun _ => rfl
  by_cases hz : ∃ l : ν, aeval (y ∘ c l) (pderiv none (P l)) = 0
  ·
    obtain ⟨l, hl⟩ := hz
    have hb : Bounded (2 * G s) (rename (c l) (pderiv none (P l))) :=
      (boundedDegree_2 _ _ (2 * G s) 0 (pderiv none (P l)) 0).2.2.2.2.2.2.2.2.2.1
        ((boundedDegree_2 _ θ (G s) 0 (P l) 0).2.2.2.2.2.2.2.2.1 (hPb l) none) (c l)
    have hsG : s ≤ 2 * G s := by have := hG.valuationStrictBound_2 s; omega
    obtain ⟨H, hH0, boundedDegree_138, hHEqSpan⟩ := valuationCondition_92 E (2 * G s) θ w T (rename (c l) (pderiv none (P l))) hgen.free
      (fun j => algOfSize hsG (hgen.evalEqZero_3.2.2 j)) hb (by rw [aeval_rename, ← hwc]; exact hP1 l)
    have h1 := hHEqSpan L' x hSpecialisesEqBy_6 (by rw [aeval_rename, hyc, halg, hl, map_zero])
    left
    refine ⟨H, hH0, boundedDegree ?_ boundedDegree_138, ?_⟩
    · have h2 : 2 * G s ≤ G^[2] s := hG.mulLeMax (i := 1) (by simpa using (hG.addBound_4 s).trans' (by omega))
        (by simp)
      exact hL.le (hG.powBoundInProof_4 h2) (by norm_num)
    · apply hinj
      rw [map_zero, ← halg]
      exact h1
  push_neg at hz

  let φ : ν → Option E.τ → Option E.τ ⊕ ν := fun l o => o.elim (.inr l) fun t => .inl (some t)
  have hInjectiveEqMvPolynomial : ∀ l, Function.Injective (φ l) := by
    intro l
    rintro (_ | t) (_ | t') h <;> simp [φ] at h ⊢
    exact h
  have hφa : ∀ l k, φ l k ≠ .inl none := by intro l k; cases k <;> simp [φ]
  choose ρ inlInProof_63 hTotalDegreeIdentity_8 inlInProof_65 vInProof_16 hMvPolynomial_15 using fun l => hH (Option E.τ) (Option E.τ ⊕ ν) (φ l) (.inl none)
    (hInjectiveEqMvPolynomial l) (hφa l) (G s) (P l) (hPb l)
  let x' : Option E.τ ⊕ ν → L := y ∘ f
  have hLeMaxLeftIdentity_15 : x' (.inl none) = 1 := ha₀
  have hVInProof_70 : ∀ l, x' ∘ φ l = y ∘ c l := by intro l; funext o; cases o <;> rfl
  have kInProof : ∀ l, aeval x' (ρ l) = 0 := fun l => by rw [((hMvPolynomial_15 l) L x' hLeMaxLeftIdentity_15).1, hVInProof_70, hAlgebraicNumbersDivisibility]
  have hNatDegreeStrictBound_2 : ∀ l k, aeval x' (pderiv (φ l k) (ρ l)) = aeval (y ∘ c l) (pderiv k (P l)) := fun l k => by
    rw [((hMvPolynomial_15 l) L x' hLeMaxLeftIdentity_15).2, hVInProof_70]
  have hpd0 : ∀ i l : ν, l ≠ i → pderiv (.inr l) (ρ i) = 0 := by
    intro i l hl
    apply pderiv_eq_zero_of_notMem_vars
    intro hm
    rcases vInProof_16 i _ hm with h | ⟨k, hk⟩
    · simp at h
    · cases k with
      | none => exact hl (Sum.inr_injective hk).symm
      | some t => simp [φ] at hk
  have hd : ∀ l, aeval x' (pderiv (.inr l) (ρ l)) ≠ 0 := fun l => by
    have := hNatDegreeStrictBound_2 l none; simp only [φ, Option.elim] at this; rw [this]; exact hz l
  let v'' : Option E.τ → Option E.τ ⊕ ν → L := fun s' => Sum.elim (fun t => if s' = t then 1 else 0)
    fun l => -aeval x' (pderiv (.inl s') (ρ l)) / aeval x' (pderiv (.inr l) (ρ l))
  have hjacImpl : (Matrix.of fun i j : ν => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    have : (Matrix.of fun i j : ν => aeval x' (pderiv (.inr j) (ρ i))) =
        Matrix.diagonal fun l => aeval x' (pderiv (.inr l) (ρ l)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · rw [Matrix.diagonal_apply_ne _ hij, Matrix.of_apply, hpd0 i j (Ne.symm hij), map_zero]
    rw [this, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun l _ => hd l
  have htan : ∀ s' i, ∑ j, v'' s' j * aeval x' (pderiv j (ρ i)) = 0 := by
    intro s' i
    rw [Fintype.sum_sum_type]
    simp only [v'', Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    rw [Finset.sum_eq_single i (fun l _ hl => by rw [hpd0 i l hl, map_zero, mul_zero]) (by simp)]
    field_simp [hd i]
    ring
  have hcard : Fintype.card (Option E.τ ⊕ ν) ≤ 2 ^ G s := by
    rw [Fintype.card_congr e]
    exact hgen.evalEqZero_3.2.1.trans ((hG.valuationStrictBound_2 s).le.trans Nat.lt_two_pow_self.le)
  have finsuppSingle_53 : ∀ l, IsWeightedHomogeneousLogHeightTheory.MatrixDerivationCondition (fun _ : Option E.τ ⊕ ν => ()) (2 ^ G s) (ρ l) := fun l =>
    ⟨⟨_, isWeightedHomogeneousGtSingle _ (inlInProof_63 l).choose_spec⟩, (hTotalDegreeIdentity_8 l).trans Nat.lt_two_pow_self.le,
      inlInProof_65 l⟩
  have hres := hS (finrank ℚ L) (2 ^ G s) (Option E.τ) ν Unit (fun _ => ()) ρ hcard finsuppSingle_53 L rfl x' v'' kInProof hjacImpl
    (fun _ _ => rfl) htan

  have hn2 : 2 ^ G s ≤ G^[2] s := hG.powLeExp (i := 1) (by simp)
  have hnd : 2 ^ G s + finrank ℚ L ≤ G^[3] s :=
    hG.add_memInProof hn2 (hdegImpl.trans (hG.bLePow 2 s))
  have hC : G (2 ^ G s + finrank ℚ L) ≤ G^[4] s := hG.powBoundInProof_4 hnd
  rcases hres with ⟨H, hH0, hHs, hAevalIdentity_5⟩ | hbound
  ·
    obtain ⟨H', hValuePos_6, hBoundedDegreeIdentity_7, hIsHomogeneous⟩ := hD E.τ _ _ H hH0 (isHomogeneousInProof_72 _ hHs.1.choose_spec) hHs.2.1 hHs.2.2
    left
    refine ⟨H', hValuePos_6, boundedDegree ?_ hBoundedDegreeIdentity_7, ?_⟩
    · have h5 : G (2 ^ G s + finrank ℚ L) + 1 ≤ G^[5] s := hG.add_memInProof hC (by have := hG.addLeMax 4 s; omega)
      have h5' : Fintype.card E.τ + 2 ≤ G^[5] s :=
        hG.up (i := 1) (by simpa using (hG.addBound_4 s).trans' (by have := hgen.evalEqZero_3.1; omega)) (by norm_num)
      exact hL.le (hG.derivIdealSheafIterate_pow_le h5 h5') (by norm_num)
    · rw [← hIsHomogeneous]
      have hxo : (fun o : Option E.τ => o.elim 1 (y ∘ T)) = x' ∘ Sum.inl := by
        funext o
        cases o with
        | none => exact hLeMaxLeftIdentity_15.symm
        | some t => rfl
      rw [hxo]
      exact hAevalIdentity_5
  right

  have hv1 : ∀ t p, v t (f p) = algebraMap L L' (v'' (some t) p) := by
    intro t p
    rcases p with (_ | t') | l
    · simp [f, v'', hv0Impl]
    · simp only [f, v'', Sum.elim_inl, Option.elim, hvT, Option.some.injEq]
      split_ifs <;> simp
    · have h1 := hNatDegreeStrictBound_2 l (some t); simp only [φ, Option.elim] at h1
      have h2 := hNatDegreeStrictBound_2 l none; simp only [φ, Option.elim] at h2
      have hc := hchain l t
      rw [hyc l, halg, halg] at hc
      have ha : algebraMap L L' (aeval (y ∘ c l) (pderiv none (P l))) ≠ 0 :=
        (map_ne_zero (algebraMap L L')).mpr (hz l)
      simp only [f, v'', Sum.elim_inr, h1, h2, map_div₀, map_neg]
      field_simp
      linear_combination hc
  have hv2Impl : ∀ p, x (f p) = algebraMap L L' (v'' none p + ∑ t, y (T t) * v'' (some t) p) := by
    intro p
    rcases p with (_ | t') | l
    · simp [f, v'', hx, ha₀]
    · simp [f, v'', hx]
    · have hAevalIdentity_28 := congrArg (aeval x') (inlInProof_63 l).choose_spec.sum_X_mul_pderiv
      simp only [map_sum, map_mul, aeval_X, map_nsmul, kInProof l, smul_zero] at hAevalIdentity_28
      rw [Fintype.sum_sum_type, Fintype.sum_option, Finset.sum_eq_single l
        (fun l' _ hl' => by rw [hpd0 l l' hl', map_zero, mul_zero]) (by simp)] at hAevalIdentity_28
      have hAevalPderiv_2 : aeval x' (pderiv (.inl none) (ρ l)) +
          ∑ t, y (T t) * aeval x' (pderiv (.inl (some t)) (ρ l)) +
            y l.1 * aeval x' (pderiv (.inr l) (ρ l)) = 0 := by
        have := hAevalIdentity_28; rw [hLeMaxLeftIdentity_15, one_mul] at this; exact this
      have hsum : ∑ t, y (T t) * (-aeval x' (pderiv (.inl (some t)) (ρ l)) / aeval x' (pderiv (.inr l) (ρ l))) =
          -(∑ t, y (T t) * aeval x' (pderiv (.inl (some t)) (ρ l))) / aeval x' (pderiv (.inr l) (ρ l)) := by
        rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
      simp only [f, v'', Sum.elim_inr, hx, Function.comp_apply]
      congr 1
      rw [hsum]
      field_simp [hd l]
      linear_combination hAevalPderiv_2

  let u : Option E.τ → θ → L := fun s' j => v'' s' (e.symm j)
  have hfe : ∀ j, f (e.symm j) = j := fun j => e.apply_symm_apply j
  have hu1 : ∀ t j, v t j = algebraMap L L' (u (some t) j) := fun t j => by
    have := hv1 t (e.symm j); rwa [hfe] at this
  have hu2 : ∀ j, x j = algebraMap L L' (u none j + ∑ t, (y ∘ T) t * u (some t) j) := fun j => by
    have := hv2Impl (e.symm j); rwa [hfe] at this
  let equivRefl : (Option E.τ → θ) ≃
      {I : Option E.τ → Option E.τ ⊕ ν // (fun _ => ()) ∘ I = (fun _ => ()) ∘ Sum.inl (β := ν)} :=
    (Equiv.arrowCongr (Equiv.refl _) e.symm).trans
      (Equiv.subtypeUnivEquiv (p := fun I : Option E.τ → Option E.τ ⊕ ν =>
        (fun _ => ()) ∘ I = (fun _ => ()) ∘ Sum.inl (β := ν)) fun _ => rfl).symm
  have hg : algebraicIndependentIdentity x v = algebraMap L L' ∘ ((fun I : {I : Option E.τ → Option E.τ ⊕ ν //
      (fun _ => ()) ∘ I = (fun _ => ()) ∘ Sum.inl (β := ν)} => (Matrix.of fun s' t => v'' s' (I.1 t)).det) ∘ equivRefl) := by
    funext I
    rw [algebraMapIdentity_616 x v u (y ∘ T) hu1 hu2 I]
    rfl
  haveI : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hr : (finrank L L' : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := L) (M := L')).ne'
  have hrel : Arithmetic.AbelianHeights.logHeightFinrank_3 L (algebraicIndependentIdentity x v) = logHeight (fun I : {I : Option E.τ → Option E.τ ⊕ ν //
      (fun _ => ()) ∘ I = (fun _ => ()) ∘ Sum.inl (β := ν)} => (Matrix.of fun s' t => v'' s' (I.1 t)).det) := by
    rw [Arithmetic.AbelianHeights.logHeightFinrank_3, hg, Arithmetic.MatrixConditionSubmonoidSingleData.heightEqFinrank, logHeight_comp_equiv, mul_div_cancel_left₀ _ hr]
  have tendstoInProof_16 : ∀ b, IsWeightedHomogeneousLogHeightTheory.logHeightInProof (fun _ : Option E.τ ⊕ ν => ()) x' b = logHeight y := by
    intro b
    unfold IsWeightedHomogeneousLogHeightTheory.logHeightInProof
    rw [show (fun l : {l : Option E.τ ⊕ ν // () = b} => x' l) =
      x' ∘ Equiv.subtypeUnivEquiv (p := fun l : Option E.τ ⊕ ν => () = b) (fun l => Subsingleton.elim _ _) from rfl, logHeight_comp_equiv,
      show x' = y ∘ e from rfl, logHeight_comp_equiv]
  simp only [tendstoInProof_16, Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_unit, nsmul_eq_mul]
    at hbound
  rw [hrel]
  have hh : 0 ≤ logHeight y := logHeight_nonneg y
  have hsn : (s : ℝ) ≤ ((2 ^ G s : ℕ) : ℝ) := by
    exact_mod_cast ((hG.valuationStrictBound_2 s).le.trans Nat.lt_two_pow_self.le)
  have hq : 1 / (((2 ^ G s : ℕ) : ℝ) + 1) * logHeight y ≤ 1 / ((s : ℝ) + 1) * logHeight y :=
    mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by linarith)) hh
  have conjInProof : (G (2 ^ G s + finrank ℚ L) : ℝ) ≤ G' s := by exact_mod_cast hL.le hC (by norm_num)
  push_cast at hbound hq
  nlinarith

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftBelowConditionCondition
