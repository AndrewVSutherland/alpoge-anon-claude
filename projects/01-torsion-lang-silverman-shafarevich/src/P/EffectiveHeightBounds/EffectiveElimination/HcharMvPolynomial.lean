module
public import P.EffectiveHeightBounds.EffectiveElimination.Equations

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {n : ℕ}

private def mvPolynomialInProof_885 (S : Finset (Fin n)) :
    MvPolynomial S ℤ →ₐ[ℤ] MvPolynomial (Fin (n + 1)) ℤ :=
  rename fun i : S => (i : Fin n).castSucc

private def polynomialMvPolynomial_79 (S : Finset (Fin n)) :
    Polynomial (MvPolynomial S ℤ) →+* MvPolynomial (Fin (n + 1)) ℤ :=
  Polynomial.eval₂RingHom (mvPolynomialInProof_885 S).toRingHom (X (Fin.last n))

private theorem polynomialEqMvPolynomial_8 (S : Finset (Fin n)) (k : ℕ) (a : MvPolynomial S ℤ) :
    polynomialMvPolynomial_79 S (Polynomial.monomial k a) =
      mvPolynomialInProof_885 S a * X (Fin.last n) ^ k := by
  simp only [polynomialMvPolynomial_79, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

private def mvPolynomialPolynomial_21 (n : ℕ) :
    MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] Polynomial (MvPolynomial (Fin n) ℤ) :=
  aeval (Fin.lastCases Polynomial.X fun i => Polynomial.C (X i))

private theorem degreeOfEqZero_6 {σ : Type*} {i : σ} {f : MvPolynomial σ ℤ}
    (h : i ∉ f.vars) : f.degreeOf i = 0 := by
  apply Nat.le_zero.mp
  rw [degreeOf_le_iff]
  intro m hm
  by_contra hNeInProof
  exact h ((mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr (by omega)⟩)

private theorem vNeLast (S : Finset (Fin n)) (a : MvPolynomial S ℤ) :
    ∀ v ∈ (mvPolynomialInProof_885 S a).vars,
      v ≠ Fin.last n ∧ ∀ x ∈ Finset.univ \ S, v ≠ x.castSucc := by
  classical
  intro v hvImpl
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ a hvImpl)
  refine ⟨Fin.castSucc_ne_last _, fun x hx heq => ?_⟩
  have hix : (i : Fin n) = x := Fin.castSucc_injective _ heq
  exact (Finset.mem_sdiff.mp hx).2 (hix ▸ i.2)

private theorem supportedMembership_12 (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    polynomialMvPolynomial_79 S p ∈
      supported ℤ {v : Fin (n + 1) | ∀ x ∈ Finset.univ \ S, v ≠ x.castSucc} := by
  simp only [polynomialMvPolynomial_79, Polynomial.coe_eval₂RingHom]
  rw [Polynomial.eval₂_eq_sum_range]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
  · exact mem_supported.mpr fun v hvImpl => (vNeLast S _ v hvImpl).2
  · exact X_mem_supported.mpr fun x _ h => Fin.castSucc_ne_last x h.symm

private theorem degreeOfLeNatDegree (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    (polynomialMvPolynomial_79 S p).degreeOf (Fin.last n) ≤ p.natDegree := by
  classical
  simp only [polynomialMvPolynomial_79, Polynomial.coe_eval₂RingHom]
  rw [Polynomial.eval₂_eq_sum_range]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOfEqZero_6 fun h =>
    (vNeLast S _ _ h).1 rfl, zero_add]
  refine (degreeOf_pow_le _ _ _).trans ?_
  simp only [degreeOf_X, ↓reduceIte, mul_one]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

private theorem pderivEqPolynomial_6 (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    pderiv (Fin.last n) (polynomialMvPolynomial_79 S p) =
      polynomialMvPolynomial_79 S (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial k a =>
    have h0 : pderiv (Fin.last n) (mvPolynomialInProof_885 S a) = 0 :=
      pderiv_eq_zero_of_notMem_vars fun h => (vNeLast S a _ h).1 rfl
    simp only [polynomialMvPolynomial_79, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.derivative_monomial, pderiv_mul, h0, pderiv_pow, pderiv_X_self,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul, map_natCast]
    ring

private theorem lamIdentity_65 (lam : Fin n → ℤ) :
    mvPolynomialInProof_262 lam (X (Fin.last n)) = ∑ l, C (lam l) * X l := by
  rw [mvPolynomialInProof_262, aeval_X, Fin.lastCases_last]

private theorem lamIdentity_99 (lam : Fin n → ℤ) (i : Fin n) :
    mvPolynomialInProof_262 lam (X i.castSucc) = X i := by
  rw [mvPolynomialInProof_262, aeval_X, Fin.lastCases_castSucc]

private theorem lamEqRename (S : Finset (Fin n)) (lam : Fin n → ℤ)
    (a : MvPolynomial S ℤ) :
    mvPolynomialInProof_262 lam (mvPolynomialInProof_885 S a) = rename (fun i : S => (i : Fin n)) a := by
  induction a using MvPolynomial.induction_on with
  | C c => simp [mvPolynomialInProof_885, mvPolynomialInProof_262]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, mvPolynomialInProof_885, rename_X, rename_X,
      lamIdentity_99]

private theorem lamEqEval (S : Finset (Fin n)) (lam : Fin n → ℤ)
    (p : Polynomial (MvPolynomial S ℤ)) :
    mvPolynomialInProof_262 lam (polynomialMvPolynomial_79 S p) =
      p.eval₂ (rename fun i : S => (i : Fin n)).toRingHom (∑ l, C (lam l) * X l) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.eval₂_add]
  | monomial k a =>
    simp only [polynomialMvPolynomial_79, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      map_mul, map_pow, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      lamEqRename, lamIdentity_65]

private theorem renameIdentity_32 (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    mvPolynomialPolynomial_21 n (polynomialMvPolynomial_79 S p) =
      p.map (rename fun i : S => (i : Fin n)).toRingHom := by
  have transcendentalAlgebraMap_9 : ∀ a : MvPolynomial S ℤ, mvPolynomialPolynomial_21 n (mvPolynomialInProof_885 S a) =
      Polynomial.C (rename (fun i : S => (i : Fin n)) a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c => simp [mvPolynomialInProof_885, mvPolynomialPolynomial_21]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp]
      simp [mvPolynomialInProof_885, mvPolynomialPolynomial_21]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.map_add]
  | monomial k a =>
    rw [polynomialEqMvPolynomial_8, map_mul, map_pow, transcendentalAlgebraMap_9, Polynomial.map_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial]
    simp [mvPolynomialPolynomial_21]

private theorem natDegreeLeDegreeOf_5 (f : MvPolynomial (Fin (n + 1)) ℤ) :
    (mvPolynomialPolynomial_21 n f).natDegree ≤ f.degreeOf (Fin.last n) := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine le_trans ?_ (monomial_le_degreeOf _ hm)
  have hsplit : mvPolynomialPolynomial_21 n (monomial m (f.coeff m)) =
      Polynomial.C (C (f.coeff m) * ∏ i : Fin n, X i ^ m i.castSucc) *
        Polynomial.X ^ m (Fin.last n) := by
    rw [mvPolynomialPolynomial_21, aeval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _,
      Fin.prod_univ_castSucc]
    simp [map_prod]
    ring
  rw [hsplit]
  exact Polynomial.natDegree_C_mul_X_pow_le _ _

private theorem natDegreeLeDegreeOf (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    p.natDegree ≤ (polynomialMvPolynomial_79 S p).degreeOf (Fin.last n) := by
  calc p.natDegree = (p.map (rename fun i : S => (i : Fin n)).toRingHom).natDegree :=
        (Polynomial.natDegree_map_eq_of_injective
          (rename_injective _ Subtype.val_injective) p).symm
    _ = (mvPolynomialPolynomial_21 n (polynomialMvPolynomial_79 S p)).natDegree := by
        rw [renameIdentity_32]
    _ ≤ _ := natDegreeLeDegreeOf_5 _

private theorem fIdentity_55 (S : Finset (Fin n))
    (f : MvPolynomial (Fin (n + 1)) ℤ)
    (hf : ∀ v ∈ f.vars, ∀ x ∈ Finset.univ \ S, v ≠ x.castSucc) :
    ∃ r, polynomialMvPolynomial_79 S r = f := by
  have hmem : f ∈ supported ℤ {v : Fin (n + 1) | ∀ x ∈ Finset.univ \ S, v ≠ x.castSucc} :=
    mem_supported.mpr fun v hvImpl => hf v hvImpl
  clear hf
  rw [supported_eq_adjoin_X] at hmem
  induction hmem using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨v, hvImpl, rfl⟩ := hy
    induction v using Fin.lastCases with
    | last => exact ⟨Polynomial.X, by simp [polynomialMvPolynomial_79]⟩
    | cast u =>
      have hu : u ∈ S := by
        by_contra hu
        exact hvImpl u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩) rfl
      exact ⟨Polynomial.C (X ⟨u, hu⟩), by simp [polynomialMvPolynomial_79, mvPolynomialInProof_885]⟩
  | algebraMap c => exact ⟨Polynomial.C (C c), by simp [polynomialMvPolynomial_79, mvPolynomialInProof_885]⟩
  | add y z _ _ hy hz =>
    obtain ⟨r, hr⟩ := hy
    obtain ⟨t, ht⟩ := hz
    exact ⟨r + t, by rw [map_add, hr, ht]⟩
  | mul y z _ _ hy hz =>
    obtain ⟨r, hr⟩ := hy
    obtain ⟨t, ht⟩ := hz
    exact ⟨r * t, by rw [map_mul, hr, ht]⟩

private theorem rangeDistinct_3 {A L : Type} [CommRing A] [Field L]
    (ι : A →+* L) {c : L} (hc : c ∈ Subfield.closure (Set.range ι)) :
    ∃ d, ι d ≠ 0 ∧ ι d * c ∈ Set.range ι := by
  rw [Subfield.mem_closure_iff] at hc
  obtain ⟨y, hy, z, hz, rfl⟩ := hc
  have hr : Subring.closure (Set.range ι) = ι.range := by
    rw [← RingHom.coe_range, Subring.closure_eq]
  rw [hr] at hy hz
  obtain ⟨a, rfl⟩ := RingHom.mem_range.mp hy
  obtain ⟨d, rfl⟩ := RingHom.mem_range.mp hz
  by_cases hd : ι d = 0
  · exact ⟨1, by simp, 0, by simp [hd]⟩
  · exact ⟨d, hd, a, by field_simp⟩

private theorem qNeEval_4 {A L : Type} [CommRing A] [Field L] (ι : A →+* L)
    (w : L) (p : Polynomial L) (hp : p ≠ 0) (hw : p.eval w = 0)
    (hc : ∀ i, ∃ d, ι d ≠ 0 ∧ ι d * p.coeff i ∈ Set.range ι) :
    ∃ q : Polynomial A, q ≠ 0 ∧ q.eval₂ ι w = 0 := by
  classical
  choose d hd0Impl hdc using hc
  have he : ι (∏ i ∈ p.support, d i) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd0Impl i
  have hlift : Polynomial.C (ι (∏ i ∈ p.support, d i)) * p ∈ Polynomial.lifts ι := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_C_mul]
    by_cases hi : i ∈ p.support
    · obtain ⟨a, ha⟩ := hdc i
      refine ⟨(∏ j ∈ p.support.erase i, d j) * a, ?_⟩
      rw [map_mul, ha, ← Finset.mul_prod_erase p.support d hi, map_mul]
      ring
    · exact ⟨0, by simp [Polynomial.notMem_support_iff.mp hi]⟩
  obtain ⟨q, hq⟩ := (Polynomial.lifts_iff_set_range _).mp hlift
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero] at hq
    rcases mul_eq_zero.mp hq.symm with h | h
    · exact he (Polynomial.C_eq_zero.mp h)
    · exact hp h
  · rw [← Polynomial.eval_map, hq, Polynomial.eval_mul, Polynomial.eval_C, hw, mul_zero]

private theorem existsLamEval {L : Type} [Field L]
    (P : Ideal (MvPolynomial (Fin n) ℤ)) (ψ : MvPolynomial (Fin n) ℤ →+* L)
    (hψ : ∀ f, ψ f = 0 ↔ f ∈ P) (S : Finset (Fin n)) (lam : Fin n → ℤ)
    (ι : MvPolynomial S ℤ →+* L)
    (hι : ι = ψ.comp (rename fun i : S => (i : Fin n)).toRingHom)
    (hinj : Function.Injective ι) (w : L) (hw : ψ (∑ l, C (lam l) * X l) = w)
    (g : Polynomial (MvPolynomial S ℤ)) (hg : 0 < g.natDegree) (hEvalEqZero : g.eval₂ ι w = 0)
    (hminImpl : ∀ r : Polynomial (MvPolynomial S ℤ), r.eval₂ ι w = 0 →
      r.natDegree < g.natDegree → r = 0)
    (δ : MvPolynomial S ℤ) (h : Fin n → Polynomial (MvPolynomial S ℤ)) (hδ : δ ≠ 0)
    (hh : ∀ i, ι δ * ψ (X i) = (h i).eval₂ ι w) (D : MvPolynomial S ℤ)
    (U B : Polynomial (MvPolynomial S ℤ)) (hD : D ≠ 0)
    (hPolynomialIdentity_2 : U * g + B * Polynomial.derivative g = Polynomial.C D) :
    ∃ s : MvPolynomialOthersDegreeOfListData n, s.DepTauCardDepData P := by
  subst hι hw
  have hkeyImpl : ∀ p, ψ (mvPolynomialInProof_262 lam (polynomialMvPolynomial_79 S p)) =
      p.eval₂ (ψ.comp (rename fun i : S => (i : Fin n)).toRingHom)
        (ψ (∑ l, C (lam l) * X l)) := by
    intro p
    rw [lamEqEval, Polynomial.hom_eval₂]
  have hNeInProof : ∀ a, a ≠ 0 → mvPolynomialInProof_262 lam (mvPolynomialInProof_885 S a) ∉ P := by
    intro a ha hmem
    apply ha
    apply hinj
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_zero]
    rw [← lamEqRename S lam]
    exact (hψ _).mpr hmem
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have hEqImpl : mvPolynomialInProof_885 S g.leadingCoeff * X (Fin.last n) ^ g.natDegree +
      polynomialMvPolynomial_79 S g.eraseLead = polynomialMvPolynomial_79 S g := by
    conv_rhs => rw [← g.eraseLead_add_C_mul_X_pow]
    simp only [polynomialMvPolynomial_79, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add,
      Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]
    ring
  refine ⟨MvPolynomialOthersDegreeOfListData.mk lam (Finset.univ \ S) g.natDegree (mvPolynomialInProof_885 S g.leadingCoeff)
    (polynomialMvPolynomial_79 S g.eraseLead) (mvPolynomialInProof_885 S δ)
    (fun i => polynomialMvPolynomial_79 S (h i)) (mvPolynomialInProof_885 S D) (polynomialMvPolynomial_79 S U)
    (polynomialMvPolynomial_79 S B), ?_⟩
  unfold MvPolynomialOthersDegreeOfListData.DepTauCardDepData MvPolynomialOthersDegreeOfListData.SubfieldWittVectorCondition MvPolynomialOthersDegreeOfListData.mvPolynomialInProof_165
    MvPolynomialOthersDegreeOfListData.mvPolynomialInProof_270 MvPolynomialOthersDegreeOfListData.LastOthersCondition MvPolynomialOthersDegreeOfListData.OthersCastSuccCondition
  dsimp only
  rw [hEqImpl]
  refine ⟨⟨hg, fun v hvImpl => vNeLast S _ v hvImpl,
    fun v hvImpl => mem_supported.mp (supportedMembership_12 S _) hvImpl, ?_,
    fun v hvImpl => vNeLast S _ v hvImpl,
    fun x _ v hvImpl => mem_supported.mp (supportedMembership_12 S _) hvImpl,
    fun v hvImpl => vNeLast S _ v hvImpl, ?_⟩, ?_, ?_,
    hNeInProof _ (Polynomial.leadingCoeff_ne_zero.mpr hg0), hNeInProof _ hδ, hNeInProof _ hD, ?_⟩
  · rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero g with hlt | h0
    · exact (degreeOfLeNatDegree S _).trans_lt hlt
    · rw [h0, map_zero, degreeOf_zero]
      exact hg
  · rw [pderivEqPolynomial_6, ← map_mul, ← map_mul, ← map_add, hPolynomialIdentity_2]
    simp only [polynomialMvPolynomial_79, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  · exact (hψ _).mp (by rw [hkeyImpl]; exact hEvalEqZero)
  · intro x _
    apply (hψ _).mp
    rw [map_sub, map_mul, lamIdentity_99, map_sub, map_mul, hkeyImpl,
      lamEqRename, ← hh x]
    simp
  · intro f hf hdegImpl hmem
    obtain ⟨r, rfl⟩ := fIdentity_55 S f hf
    have hr : r.natDegree < g.natDegree :=
      (natDegreeLeDegreeOf S r).trans_lt hdegImpl
    rw [hminImpl r (by rw [← hkeyImpl]; exact (hψ _).mpr hmem) hr, map_zero]

private theorem existsAevalToRingHom_2 {L : Type} [Field L] [CharZero L]
    (htargetInProof_2 : CharZeroLamCondition_3) (coeToRingHomInProof_2 : IsDomainCharZeroCondition_6)
    (P : Ideal (MvPolynomial (Fin n) ℤ)) (ψ : MvPolynomial (Fin n) ℤ →+* L)
    (hψ : ∀ f, ψ f = 0 ↔ f ∈ P) : ∃ s : MvPolynomialOthersDegreeOfListData n, s.DepTauCardDepData P := by
  set x : Fin n → L := fun i => ψ (X i) with hx
  have hIdealIdentity_3 : ∀ f, ψ f = aeval x f := by
    have h : ψ = (aeval x).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by simp) (fun i => by simp [x])
    intro f
    rw [h]
    rfl
  obtain ⟨S, lam, hind, halg, hmem⟩ := htargetInProof_2 L n x
  set ι : MvPolynomial S ℤ →+* L :=
    ψ.comp (rename fun i : S => (i : Fin n)).toRingHom with algebraicClosureAlgebraMap_2
  have hInjectiveEqIsFractionRing : Function.Injective ι := by
    intro a b hab
    apply algebraicIndependent_iff_injective_aeval.mp hind
    simpa [ι, hIdealIdentity_3, aeval_rename, Function.comp_def] using hab
  set w : L := ∑ i, (lam i : L) * x i with starInProof_8
  have hw : ψ (∑ l, C (lam l) * X l) = w := by simp [w, x, map_sum]
  have hK : ∀ c ∈ IntermediateField.adjoin ℚ (x '' ↑S),
      c ∈ Subfield.closure (Set.range ι) := by
    intro c hc
    let F : IntermediateField ℚ L := (Subfield.closure (Set.range ι)).toIntermediateField
      fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q
    have hle : IntermediateField.adjoin ℚ (x '' ↑S) ≤ F := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, hi, rfl⟩
      exact Subfield.subset_closure ⟨X ⟨i, hi⟩, by simp [ι, x]⟩
    exact hle hc
  let _ : Algebra (MvPolynomial S ℤ) L := ι.toAlgebra
  have hIsAlgebraicEqBy_30 : IsAlgebraic (MvPolynomial S ℤ) w := by
    obtain ⟨p, hp0, hAevalEqPow⟩ := halg
    obtain ⟨q, hq0Impl, hqw⟩ := qNeEval_4 ι w (p.map (algebraMap _ L))
      (Polynomial.map_ne_zero hp0)
      (by rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact hAevalEqPow)
      fun i => rangeDistinct_3 ι
        (by rw [Polynomial.coeff_map]; exact hK _ (p.coeff i).2)
    exact ⟨q, hq0Impl, by rw [Polynomial.aeval_def]; exact hqw⟩
  have hclos : ∀ i,
      x i ∈ Subfield.closure (Set.range (algebraMap (MvPolynomial S ℤ) L) ∪ {w}) := by
    intro i
    have hKG : ∀ c ∈ IntermediateField.adjoin ℚ (x '' ↑S),
        c ∈ Subfield.closure (Set.range ι ∪ {w}) :=
      fun c hc => Subfield.closure_mono Set.subset_union_left (hK c hc)
    let G : IntermediateField (IntermediateField.adjoin ℚ (x '' ↑S)) L :=
      (Subfield.closure (Set.range ι ∪ {w})).toIntermediateField fun k => hKG _ k.2
    have hle : IntermediateField.adjoin (IntermediateField.adjoin ℚ (x '' ↑S)) {w} ≤ G :=
      IntermediateField.adjoin_simple_le_iff.mpr (Subfield.subset_closure (Or.inr rfl))
    exact hle (hmem i)
  obtain ⟨g, hg, hEvalEqZero, finitePlace_25, δ, h, hδ, hh, D, U, B, hD, hPolynomialIdentity_2⟩ :=
    coeToRingHomInProof_2 (MvPolynomial S ℤ) L hInjectiveEqIsFractionRing w hIsAlgebraicEqBy_30 n x hclos
  rw [Polynomial.aeval_def] at hEvalEqZero
  refine existsLamEval P ψ hψ S lam ι rfl hInjectiveEqIsFractionRing w hw g hg hEvalEqZero
    (fun r hr hd => finitePlace_25 r (by rw [Polynomial.aeval_def]; exact hr) hd) δ h hδ
    (fun i => ?_) D U B hD hPolynomialIdentity_2
  have hhi := hh i
  rw [Polynomial.aeval_def] at hhi
  exact hhi

theorem hcharMvPolynomial : OfListCondition_2 := by
  intro htargetInProof_2 coeToRingHomInProof_2 n P hP hchar
  have := hP
  let ψ : MvPolynomial (Fin n) ℤ →+* FractionRing (MvPolynomial (Fin n) ℤ ⧸ P) :=
    (algebraMap (MvPolynomial (Fin n) ℤ ⧸ P) _).comp (Ideal.Quotient.mk P)
  have hψ : ∀ f, ψ f = 0 ↔ f ∈ P := fun f => by
    simp only [ψ, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  have : CharZero (FractionRing (MvPolynomial (Fin n) ℤ ⧸ P)) :=
    charZero_of_inj_zero fun m hm => by
      have h1 : ψ (C (m : ℤ)) = 0 := by
        rw [show (C (m : ℤ) : MvPolynomial (Fin n) ℤ) = (m : MvPolynomial (Fin n) ℤ) by simp,
          map_natCast]
        exact hm
      exact_mod_cast hchar _ ((hψ _).mp h1)
  exact existsAevalToRingHom_2 htargetInProof_2 coeToRingHomInProof_2 P ψ hψ

end Arithmetic.AbelianHeights
