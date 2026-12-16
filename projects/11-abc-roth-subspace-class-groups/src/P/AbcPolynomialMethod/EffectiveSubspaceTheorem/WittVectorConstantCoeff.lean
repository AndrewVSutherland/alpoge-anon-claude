import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.PrimeSupportCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section Taylor
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

private theorem wittVectorMapCoeffEq {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E) (f
    : A →+* B)
    (z : Pt p ι A) : Pt.map g (Pt.map f z) = Pt.map (g.comp f) z := by
  funext l
  ext j
  simp only [Pt.map, WittVector.map_coeff, RingHom.comp_apply]

private theorem aevalIdentityIdentity_34 {A B : Type} [CommRing A] [CommRing B] (f : idealMvPowerSeries A dep →+* idealMvPowerSeries B dep)
    (hf : ∀ v, f (X v) = X v) : Pt.map f (aevalIdentity p dep A) = aevalIdentity p dep B := by
  funext l
  ext1 j
  rw [Pt.map, WittVector.map_coeff]
  by_cases hj : j < dep l
  · rw [DepWittVectorTheory.aevalIdentityIdentity hj, DepWittVectorTheory.aevalIdentityIdentity hj, hf]
  · simp [aevalIdentity, hj]

private theorem depIdentity_65 (x : Pt p ι S) (I : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries K dep) :
    (ev K dep (Pt.map (C : S →+* idealMvPowerSeries S dep) x + aevalIdentity p dep S) Q).coeff I = ev K dep x (D p K I Q) := by
  have h : mapAlgHom (ev K dep x) (isRelPrimeBind p dep K Q) =
      ev K dep (Pt.map (C : S →+* idealMvPowerSeries S dep) x + aevalIdentity p dep S) Q := by
    rw [isRelPrimeBind, subfieldIdentity, Pt.addIdentity_41, wittVectorMapCoeffEq,
      aevalIdentityIdentity_34 (A := idealMvPowerSeries K dep) (B := S) _ fun v => by
          rw [RingHom.coe_coe, mapAlgHom_apply, map_X]]
    refine DFunLike.congr_fun (evalIdentity_5 fun l => ?_) Q
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
    congr 1
    refine DepWittVectorTheory.wittVectorIffCoeff.2 fun j hj => ?_
    rw [Pt.map, Pt.map, WittVector.map_coeff, WittVector.map_coeff, DepWittVectorTheory.aevalIdentityIdentity hj]
    exact (map_C _ _).trans (congrArg C (depEqCoeff x _))
  rw [← h, mapAlgHom_apply, coeff_map]
  rfl
end Taylor

section Shift
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] {N :
    ℕ} (m : ℕ)
  (j₁ j₂ : Fin N)

private def aevalIdentity_400 : Pt p (Fin N) (idealMvPowerSeries S fun _ : Fin N => m + 1) :=
  fun l => if l = j₁ ∨ l = j₂ then aevalIdentity p (fun _ : Fin N => m + 1) S l else 0

private def mvPolynomialElimInr_5 (z : Pt p (Fin N) (MvPolynomial (elimInr fun _ : Fin N => m + 1) S)) :
    Pt p (Fin N) (MvPolynomial (elimInr fun _ : Fin N => m + 1) (idealMvPowerSeries S fun _ : Fin N => m + 1)) :=
  Pt.map ((mapAlgHom (IsScalarTower.toAlgHom K S (idealMvPowerSeries S fun _ : Fin N => m + 1)) :
      MvPolynomial (elimInr fun _ : Fin N => m + 1) S →ₐ[K]
        MvPolynomial (elimInr fun _ : Fin N => m + 1) (idealMvPowerSeries S fun _ : Fin N => m + 1)) : _ →+* _) z +
    Pt.map ((IsScalarTower.toAlgHom K (idealMvPowerSeries S fun _ : Fin N => m + 1)
      (MvPolynomial (elimInr fun _ : Fin N => m + 1) (idealMvPowerSeries S fun _ : Fin N => m + 1)) :
      (idealMvPowerSeries S fun _ : Fin N => m + 1) →ₐ[K] MvPolynomial (elimInr fun _ : Fin N => m + 1) (idealMvPowerSeries S fun _ :
          Fin N => m + 1)) :
        _ →+* _) (aevalIdentity_400 p S m j₁ j₂)

private def wittVector_88 (u : Fin 2 → WittVector p S) : Fin 2 → WittVector p (idealMvPowerSeries S fun _ : Fin N => m +
    1) :=
  fun i => WittVector.map (C : S →+* idealMvPowerSeries S fun _ : Fin N => m + 1) (u
      i) + aevalIdentity_400 p S m j₁ j₂ (![j₁, j₂] i)
end Shift

section Extract
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {N m : ℕ} {j₁ j₂ : Fin N}

omit [Fact (Nat.Prime p)] in
private theorem filterIdentity_35 (a : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) :
    heightOneSpectrumValuation_6 m j₁ j₂ p (a.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) = heightOneSpectrumValuation_6 m j₁ j₂ p a :=
        by
  have h0 : heightOneSpectrumValuation_6 m j₁ j₂ p (a.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) = 0 := by
    rw [heightOneSpectrumValuation_6, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun v hvImpl => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at hvImpl
    rw [arithmeticRoth_39, if_pos (by tauto), smul_zero]
  conv_rhs => rw [← Finsupp.filter_add_filter_not a fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂]
  unfold heightOneSpectrumValuation_6 at h0 ⊢
  rw [map_add, h0, add_zero]

private theorem fEqZero_14 {f : ProjectiveVarietiesCondition fun _ : Fin N => m + 1}
    (hf : ∀ v ∈ f.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) (h0 : heightOneSpectrumValuation_6 m j₁ j₂ p f = 0) : f = 0 := by
  rw [heightOneSpectrumValuation_6, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at h0
  by_contra hNeInProof
  obtain ⟨v, hvImpl⟩ := Finsupp.ne_iff.1 hNeInProof
  have hmem : v ∈ f.support := Finsupp.mem_support_iff.2 hvImpl
  have h := h0 v hmem
  rw [arithmeticRoth_39, if_neg (not_or.2 (hf v hmem)), smul_eq_mul] at h
  exact hvImpl ((mul_eq_zero.1 h).resolve_right (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))

omit [Fact (Nat.Prime p)] in
private theorem monomialIdentity_39 {S : Type} [CommRing S] [Algebra K S] (t : S)
    (z : Pt p (Fin N) (MvPolynomial (elimInr fun _ : Fin N => m + 1) S))
    (hz : ∀ v : elimInr (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v)
    (a : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) (ha : ∀ v ∈ a.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) :
    ev K (fun _ : Fin N => m + 1) z (monomial a 1) = monomial a (t ^ ((m + 1) * heightOneSpectrumValuation_6 m j₁
        j₂ p a)) := by
  rw [ev, aeval_monomial, map_one, one_mul]
  have e : ∀ v ∈ a.support, ((z v.1.1).coeff v.1.2) ^ a v =
      C ((t ^ ((m + 1) * p ^ v.1.2)) ^ a v) * X v ^ a v := by
    intro v hvImpl
    rw [hz v (ha v hvImpl).1 (ha v hvImpl).2, mul_pow, ← map_pow]
  refine (Finset.prod_congr rfl e).trans ?_
  rw [Finset.prod_mul_distrib, prod_X_pow_eq_monomial, ← map_prod, C_mul_monomial, mul_one]
  congr 1
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, heightOneSpectrumValuation_6, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun v hvImpl => ?_
  rw [arithmeticRoth_39, if_neg (not_or.2 (ha v hvImpl)), smul_eq_mul]
  ring

private theorem monomialIdentity_20 (a : ProjectiveVarietiesCondition fun _ : Fin N => m + 1)
    (ha : ∀ v ∈ a.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) :
    mvPolynomialElimInr_4 m j₁ j₂ K (monomial a 1) = monomial a 1 := by
  rw [mvPolynomialElimInr_4, aeval_monomial, map_one, one_mul]
  refine (Finset.prod_congr rfl fun v hvImpl => ?_).trans prod_X_pow_eq_monomial
  dsimp only
  rw [if_neg (ha v hvImpl).1, if_neg (ha v hvImpl).2]

private theorem monomialEqConstantCoeff {S : Type} [CommRing S] [Algebra K S] (hNeInProof : j₁ ≠ j₂)
    (u : Fin 2 → WittVector p S) (z : Pt p (Fin N) (MvPolynomial (elimInr fun _ : Fin N => m + 1) S))
    (h1 : WittVector.map constantCoeff (z j₁) = u 0) (h2 : WittVector.map constantCoeff (z j₂) = u
        1)
    (a : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) (ha : ∀ v ∈ a.support, ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) :
    ∃ q : idealMvPowerSeries K fun _ : Fin 2 => m + 1, mvPolynomialElimInr_4 m j₁ j₂ K (monomial a 1) = C q ∧
      ev K (fun _ : Fin 2 => m + 1) u q = constantCoeff (ev K (fun _ : Fin N => m + 1) z (monomial
          a 1)) := by
  refine ⟨∏ v ∈ a.support, X (⟨(if v.1.1 = j₁ then 0 else 1, v.1.2), v.2⟩ : elimInr fun _ : Fin 2 => m
      + 1) ^ a v,
    ?_, ?_⟩
  · rw [mvPolynomialElimInr_4, aeval_monomial, map_one, one_mul]
    refine (Finset.prod_congr rfl fun v hvImpl => ?_).trans (map_prod C _ _).symm
    dsimp only
    refine (congrArg (· ^ a v) ?_).trans (map_pow C _ _).symm
    split_ifs with h h' <;> first | rfl | exact absurd ⟨h, h'⟩ (ha v hvImpl)
  · have hR : ev K (fun _ : Fin N => m + 1) z (monomial a 1) = ∏ v ∈ a.support, ((z v.1.1).coeff
      v.1.2) ^ a v := by
      rw [ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [hR]
    refine (map_prod _ _ _).trans ((Finset.prod_congr rfl fun v hvImpl => ?_).trans
        (map_prod _ _ _).symm)
    refine (map_pow _ _ _).trans ((congrArg (· ^ a v) ?_).trans (map_pow _ _ _).symm)
    refine (depEqCoeff u _).trans ?_
    show (u (if v.1.1 = j₁ then 0 else 1)).coeff v.1.2 = constantCoeff ((z v.1.1).coeff v.1.2)
    rw [← WittVector.map_coeff]
    have hv' : v.1.1 = j₁ ∨ v.1.1 = j₂ := by have := ha v hvImpl; tauto
    rcases hv' with h | h
    · rw [if_pos h, h, h1]
    · have h' : v.1.1 ≠ j₁ := fun e => hNeInProof (e.symm.trans h)
      rw [if_neg h', h, h2]

private theorem coeffEqCoeffTwo {S : Type} [CommRing S] [Algebra K S] (hNeInProof : j₁ ≠ j₂)
    (P : idealMvPowerSeries K fun _ : Fin N => m + 1) (b : ProjectiveVarietiesCondition fun _ : Fin N => m + 1)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)
    (hminImpl : ∀ a ∈ P.support, heightOneSpectrumValuation_6 m j₁ j₂ p b ≤ heightOneSpectrumValuation_6 m j₁ j₂ p a)
    (u : Fin 2 → WittVector p S) (t : S) (z : Pt p (Fin N) (MvPolynomial (elimInr fun _ : Fin N => m +
        1) S))
    (h1 : WittVector.map constantCoeff (z j₁) = u 0) (h2 : WittVector.map constantCoeff (z j₂) = u
        1)
    (hz : ∀ v : elimInr (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v) :
    (ev K (fun _ : Fin N => m + 1) z P).coeff b =
      t ^ ((m + 1) * heightOneSpectrumValuation_6 m j₁ j₂ p b) * ev K (fun _ : Fin 2 => m + 1) u (coeffTwo m j₁ j₂
          K b P) := by
  rw [coeffTwo]
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, coeff_sum, map_sum, coeff_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hsmImpl : monomial α (P.coeff α) = P.coeff α • monomial α (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hsmImpl, map_smul, map_smul, coeff_smul, coeff_smul, map_smul, mul_smul_comm]
  congr 1
  have hsplit : monomial α (1 : K) = monomial (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) 1 *
      monomial (α.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) 1 := by
    rw [monomial_mul, mul_one, Finsupp.filter_add_filter_not]
  have hout : ∀ v ∈ (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂).support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂
      := by
    intro v hvImpl
    rw [Finsupp.support_filter, Finset.mem_filter] at hvImpl
    exact hvImpl.2
  have hinImpl : ∀ v ∈ (α.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)).support, ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠
      j₂) := by
    intro v hvImpl
    rw [Finsupp.support_filter, Finset.mem_filter] at hvImpl
    exact hvImpl.2
  obtain ⟨q, hq1Impl, hq2Impl⟩ := monomialEqConstantCoeff (K := K) hNeInProof u z h1 h2 _ hinImpl
  have hw : heightOneSpectrumValuation_6 m j₁ j₂ p b ≤ heightOneSpectrumValuation_6 m j₁ j₂ p (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1
      ≠ j₂) := by
    rw [filterIdentity_35]
    exact hminImpl α hα
  rw [hsplit, map_mul, map_mul, monomialIdentity_39 t z hz _ hout, monomialIdentity_20 _
      hout, hq1Impl,
    coeff_monomial_mul', coeff_monomial_mul', coeff_C]
  by_cases hle : (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) ≤ b
  · have heq : (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) = b := by
      refine le_antisymm hle (tsub_eq_zero_iff_le.1 ?_)
      refine fEqZero_14 (p := p) (j₁ := j₁) (j₂ := j₂)
        (fun v hvImpl => hb v (Finsupp.support_tsub hvImpl)) ?_
      have h4 : heightOneSpectrumValuation_6 m j₁ j₂ p b = heightOneSpectrumValuation_6 m j₁ j₂ p (α.filter fun v => v.1.1 ≠ j₁ ∧
          v.1.1 ≠ j₂) +
          heightOneSpectrumValuation_6 m j₁ j₂ p (b - α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) := by
        conv_lhs => rw [← add_tsub_cancel_of_le hle]
        exact map_add (Finsupp.weight (arithmeticRoth_39 m j₁ j₂ p)) _ _
      omega
    subst heq
    rw [if_pos le_rfl, if_pos le_rfl, tsub_self, if_pos rfl, one_mul, ← constantCoeff_eq, hq2Impl]
  · rw [if_neg hle, if_neg hle, map_zero, mul_zero]

private theorem aevalIdentityIdentity_66 {S : Type} [CommRing S] (v : elimInr fun _ : Fin N => m + 1) :
    (aevalIdentity_400 p S m j₁ j₂ v.1.1).coeff v.1.2 = if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 := by
  simp only [aevalIdentity_400]
  split_ifs
  · exact DepWittVectorTheory.aevalIdentityEqZero v
  · exact WittVector.zero_coeff _ _ _

private theorem aevalIdentityEqFinsupp {S : Type} [CommRing S] [Algebra K S]
    (J : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) (I : ProjectiveVarietiesCondition fun _ : Fin 2 => m + 1) :
    (ev K (fun _ : Fin N => m + 1) (aevalIdentity_400 p S m j₁ j₂) (monomial J 1)).coeff
        (Finsupp.mapDomain (elimInr_15 m j₁ j₂) I) =
      if J = Finsupp.mapDomain (elimInr_15 m j₁ j₂) I then 1 else 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  simp only [aevalIdentityIdentity_66]
  by_cases hJImpl : ∀ v ∈ J.support, v.1.1 = j₁ ∨ v.1.1 = j₂
  · have e : ∏ v ∈ J.support, (if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 :
        MvPolynomial (elimInr fun _ : Fin N => m + 1) S) ^ J v = monomial J 1 := by
      rw [← prod_X_pow_eq_monomial]
      exact Finset.prod_congr rfl fun v hvImpl => by rw [if_pos (hJImpl v hvImpl)]
    rw [e, coeff_monomial]
  · push_neg at hJImpl
    obtain ⟨v, hvImpl, hv'⟩ := hJImpl
    have hrange : v ∉ Set.range (elimInr_15 m j₁ j₂) := by
      rintro ⟨w, rfl⟩
      have hσ : ∀ i : Fin 2, ![j₁, j₂] i = j₁ ∨ ![j₁, j₂] i = j₂ := by
        intro i
        fin_cases i <;> simp
      exact (hσ w.1.1).elim hv'.1 hv'.2
    have e0 : ∏ v ∈ J.support, (if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 :
        MvPolynomial (elimInr fun _ : Fin N => m + 1) S) ^ J v = 0 :=
      Finset.prod_eq_zero hvImpl (by
          rw [if_neg (not_or.2 hv'), zero_pow (Finsupp.mem_support_iff.1 hvImpl)])
    rw [e0, if_neg]
    · simp
    intro e
    exact Finsupp.mem_support_iff.1 hvImpl (by
        rw [e]; exact Finsupp.mapDomain_of_notMem_range _ _ hrange)

private theorem elimInrGtAdd (hNeInProof : j₁ ≠ j₂) :
    Function.Injective (elimInr_15 m j₁ j₂ : elimInr (fun _ : Fin 2 => m + 1) → elimInr fun _ : Fin N =>
        m + 1) := by
  intro v w h
  have h' := congrArg Subtype.val h
  simp only [elimInr_15, Prod.mk.injEq] at h'
  refine Subtype.ext (Prod.ext ?_ h'.2)
  have key : ∀ i i' : Fin 2, ![j₁, j₂] i = ![j₁, j₂] i' → i = i' := by
    intro i i' e
    fin_cases i <;> fin_cases i' <;> simp at e ⊢ <;> first | exact hNeInProof e | exact hNeInProof e.symm
  exact key _ _ h'.1

private theorem coeffEqFinsupp {S : Type} [CommRing S] [Algebra K S]
    (z : Pt p (Fin N) (MvPolynomial (elimInr fun _ : Fin N => m + 1) S)) (P : idealMvPowerSeries K fun _ : Fin N => m +
        1)
    (b : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) (I : ProjectiveVarietiesCondition fun _ : Fin 2 => m + 1) :
    ((ev K (fun _ : Fin N => m + 1) (mvPolynomialElimInr_5 p K S m j₁ j₂ z) P).coeff b).coeff
        (Finsupp.mapDomain (elimInr_15 m j₁ j₂) I) =
      (ev K (fun _ : Fin N => m + 1) z (D p K (Finsupp.mapDomain (elimInr_15 m j₁ j₂) I)
          P)).coeff b := by
  have key : ∀ (F : MvPolynomial (elimInr fun _ : Fin N => m + 1) S) (c : idealMvPowerSeries S fun _ : Fin N => m + 1),
      ((mapAlgHom (IsScalarTower.toAlgHom K S (idealMvPowerSeries S fun _ : Fin N => m + 1)) F *
        IsScalarTower.toAlgHom K (idealMvPowerSeries S fun _ : Fin N => m + 1)
          (MvPolynomial (elimInr fun _ : Fin N => m + 1) (idealMvPowerSeries S fun _ : Fin N => m + 1)) c).coeff b).coeff
          (Finsupp.mapDomain (elimInr_15 m j₁ j₂) I) =
        F.coeff b * c.coeff (Finsupp.mapDomain (elimInr_15 m j₁ j₂) I) := by
    intro F c
    rw [IsScalarTower.toAlgHom_apply, algebraMap_eq, mul_comm, coeff_C_mul, mapAlgHom_apply,
        coeff_map]
    simp only [RingHom.coe_coe, IsScalarTower.toAlgHom_apply, algebraMap_eq]
    rw [mul_comm, coeff_C_mul]
  rw [mvPolynomialElimInr_5, aevalIdentity_10 _ _ P (s := insert (Finsupp.mapDomain (elimInr_15 m j₁ j₂) I) (isRelPrimeBind p _ K
      P).support)
    (Finset.subset_insert _ _), coeff_sum, coeff_sum,
    Finset.sum_eq_single_of_mem _ (Finset.mem_insert_self _ _)]
  · rw [← subfieldIdentity, ← subfieldIdentity, key, aevalIdentityEqFinsupp, if_pos rfl, mul_one]
  · intro J _ hJImpl
    rw [← subfieldIdentity, ← subfieldIdentity, key, aevalIdentityEqFinsupp, if_neg hJImpl, mul_zero]

private theorem wittVectorEqAdd_2 {S : Type} [CommRing S] [Algebra K S] (hNeInProof : j₁ ≠ j₂)
    (u : Fin 2 → WittVector p S) (I : ProjectiveVarietiesCondition fun _ : Fin 2 => m + 1) (Q : idealMvPowerSeries K fun _ : Fin 2 => m + 1) :
    (ev K (fun _ : Fin 2 => m + 1) (wittVector_88 p S m j₁ j₂ u) Q).coeff
        (Finsupp.mapDomain (elimInr_15 m j₁ j₂) I) =
      ev K (fun _ : Fin 2 => m + 1) u (D p K I Q) := by
  rw [← depIdentity_65 u I Q, ← coeff_rename_mapDomain _ (elimInrGtAdd hNeInProof)]
  refine congrArg (fun F : idealMvPowerSeries S (fun _ : Fin N => m + 1) => F.coeff (Finsupp.mapDomain (elimInr_15
      m j₁ j₂) I)) ?_
  have h := subfieldIdentity ((rename (elimInr_15 m j₁ j₂)).restrictScalars K :
    (idealMvPowerSeries S fun _ : Fin 2 => m + 1) →ₐ[K] idealMvPowerSeries S fun _ : Fin N => m + 1)
    (Pt.map (C : S →+* idealMvPowerSeries S fun _ : Fin 2 => m + 1) u + aevalIdentity p (fun _ : Fin 2 => m + 1) S) Q
  rw [AlgHom.restrictScalars_apply] at h
  rw [h]
  refine DFunLike.congr_fun (evalIdentity_5 (p := p) (ι := Fin 2) (K := K) (dep := fun _ : Fin 2 => m + 1)
    (S := idealMvPowerSeries S fun _ : Fin N => m + 1) fun i => ?_) Q
  simp only [wittVector_88, Pt.map, Pi.add_apply]
  rw [map_add, map_add, map_add]
  congr 1
  · refine DepWittVectorTheory.wittVectorIffCoeff.2 fun k _ => ?_
    simp [WittVector.map_coeff]
  · refine DepWittVectorTheory.wittVectorIffCoeff.2 fun k hk => ?_
    have hσ : aevalIdentity_400 p S m j₁ j₂ (![j₁, j₂] i) = aevalIdentity p (fun _ : Fin N => m + 1) S (![j₁, j₂]
        i) := by
      simp only [aevalIdentity_400]
      rw [if_pos]
      fin_cases i <;> simp
    rw [hσ, WittVector.map_coeff, DepWittVectorTheory.aevalIdentityIdentity (dep := fun _ : Fin N => m + 1) (l :=
        ![j₁, j₂] i) hk,
      DepWittVectorTheory.aevalIdentityIdentity (dep := fun _ : Fin 2 => m + 1) (l := i) hk]
    simp only [RingHom.coe_coe, AlgHom.coe_restrictScalars', rename_X]
    rfl

private theorem wittVectorIdentity_95 {S : Type} [CommRing S] [Algebra K S]
    (z : Pt p (Fin N) (MvPolynomial (elimInr fun _ : Fin N => m + 1) S)) (l : Fin N) :
    WittVector.map constantCoeff (mvPolynomialElimInr_5 p K S m j₁ j₂ z l) =
      WittVector.map (C : S →+* idealMvPowerSeries S fun _ : Fin N => m + 1) (WittVector.map constantCoeff (z l)) +
        aevalIdentity_400 p S m j₁ j₂ l := by
  simp only [mvPolynomialElimInr_5, Pi.add_apply, Pt.map]
  rw [map_add]
  congr 1
  ext k
  simp [WittVector.map_coeff, mapAlgHom_apply, constantCoeff_map]

private theorem coeffEqPow_3 {S : Type} [CommRing S] [Algebra K S]
    (z : Pt p (Fin N) (MvPolynomial (elimInr fun _ : Fin N => m + 1) S)) (t : S)
    (hz : ∀ v : elimInr (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v)
    (v : elimInr fun _ : Fin N => m + 1) (h1 : v.1.1 ≠ j₁) (h2 : v.1.1 ≠ j₂) :
    (mvPolynomialElimInr_5 p K S m j₁ j₂ z v.1.1).coeff v.1.2 =
      C ((C t : idealMvPowerSeries S fun _ : Fin N => m + 1) ^ ((m + 1) * p ^ v.1.2)) * X v := by
  have h0 : aevalIdentity_400 p S m j₁ j₂ v.1.1 = 0 := by
    simp only [aevalIdentity_400]
    exact if_neg (not_or.2 ⟨h1, h2⟩)
  simp only [mvPolynomialElimInr_5, Pi.add_apply, Pt.map]
  rw [h0, map_zero, add_zero, WittVector.map_coeff, hz v h1 h2]
  simp [mapAlgHom_apply]
end Extract

theorem wittVectorConstantCoeff_4 : PrimeSupportCondition_7 := by
  intro p _ K _ S _ _ N m j₁ j₂ hNeInProof P b hb hminImpl u t z hz1Impl hz2 hz I
  have hLogEqBy_12 : WittVector.map constantCoeff (z j₂) = u 1 := by
    rw [hz2]
    ext k
    simp [WittVector.map_coeff]
  have hE := coeffEqCoeffTwo (S := idealMvPowerSeries S fun _ : Fin N => m + 1) hNeInProof P b hb hminImpl
    (wittVector_88 p S m j₁ j₂ u) (C t) (mvPolynomialElimInr_5 p K S m j₁ j₂ z)
    (by rw [wittVectorIdentity_95, hz1Impl]; simp [wittVector_88])
    (by rw [wittVectorIdentity_95, hLogEqBy_12]; simp [wittVector_88])
    (fun v h1 h2 => coeffEqPow_3 z t hz v h1 h2)
  rw [← coeffEqFinsupp z P b I, hE, ← map_pow, coeff_C_mul, wittVectorEqAdd_2 hNeInProof u I]

end ExplicitBounds.SubspaceTheorem
