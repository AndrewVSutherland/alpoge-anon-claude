import P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionMonicCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.DepSupported
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import P.AbcPolynomialMethod.DerivativeIdealElimination.Comp

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory

private abbrev subalgebraInProof_131 (K : Type) [Field K] {r n : ℕ} (S : Set (elimInr (depInProof r n))) :
    Subalgebra K (idealMvPowerSeries (idealMvPowerSeries K (depInProof r n)) (depInProof r n)) :=
  (MvPolynomial.mapAlgHom (σ := elimInr (depInProof r n)) (supported K S).val).range

private theorem subalgebraMembership_14 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {r n : ℕ}
    {S : Set (elimInr (depInProof r n))}
    (hS : ElimInrCondition S) {u : elimInr (depInProof r n)} (hu : u ∈ S) :
    isRelPrimeBind p (depInProof r n) K (X u) ∈ subalgebraInProof_131 K S := by
  have hC : ∀ t ∈ S, C (X t) ∈ subalgebraInProof_131 K S := fun t ht =>
    ⟨C ⟨X t, mvPolynomialMemSupported_2 ht⟩, by simp⟩
  have hX : ∀ t, (X t : idealMvPowerSeries (idealMvPowerSeries K (depInProof r n)) (depInProof r n)) ∈ subalgebraInProof_131 K S :=
      fun t => ⟨X t, by simp⟩
  have hc : depInProof_6 p K u ∈ subalgebraInProof_131 K S :=
    depMemA u (subalgebraInProof_131 K S).toSubring
      (fun t ht => hC t (hS u hu t ht.1 ht.2.le)) fun t _ => hX t
  have h : isRelPrimeBind p (depInProof r n) K (X u) = depInProof_6 p K u + C (X u) + X u := by rw [depInProof_6]; ring
  rw [h]
  exact add_mem (add_mem hc (hC u hu)) (hX u)

theorem supportedSubalgebra : PrimeSupportedCondition := by
  intro p _ K _ r n S hS I F hF
  have hle : supported K S ≤ (subalgebraInProof_131 K S).comap (isRelPrimeBind p (depInProof r n) K) :=
    Algebra.adjoin_le (by rintro _ ⟨u, hu, rfl⟩; exact subalgebraMembership_14 p K hS hu)
  obtain ⟨G, hG⟩ := hle hF
  have hG' : MvPolynomial.mapAlgHom (supported K S).val G = isRelPrimeBind p (depInProof r n) K F := hG
  change ((isRelPrimeBind p (depInProof r n) K) F).coeff I ∈ supported K S
  rw [← hG']
  simp [MvPolynomial.mapAlgHom]

end Arithmetic.WittCoordinateVanishing

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

private theorem killComplEqCoeff {R σ τ : Type} [CommRing R] {f : σ → τ} (hf : Function.Injective f)
    (β : σ →₀ ℕ) (G : MvPolynomial τ R) : (killCompl hf G).coeff β = G.coeff (β.mapDomain f) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hs : ↑s.support ⊆ Set.range f
    · rw [← mapDomain_comapDomain f hf s hs, killCompl_monomial_mapDomain, coeff_monomial,
          coeff_monomial]
      simp only [(mapDomain_injective hf).eq_iff]
    · have hNeInProof : s ≠ β.mapDomain f := by
        rintro rfl
        refine hs fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hx)
        exact ⟨y, rfl⟩
      rw [killCompl_monomial_eq_zero_of_not_subset hf c hs, coeff_monomial]
      simp [hNeInProof]
  | add G H hG hH => simp [hG, hH]

private theorem finsuppIdentity_6 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (β : σ →₀ ℕ) :
    weight w (β.mapDomain g) = weight (w ∘ g) β := by
  rw [weight_apply, weight_apply, sum_mapDomain_index (by simp) (by simp [add_mul])]
  rfl

private theorem finsuppEqSum_5 (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (a : ProjectiveVarietiesCondition dep) :
    weight (fun v : elimInr dep => p ^ v.1.2) a = ∑ l, mapDomainEqDegree p a l := by
  simp only [mapDomainEqDegree, weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

private theorem weightIdentity_2 (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    {a b c : ProjectiveVarietiesCondition dep}
    (h : mapDomainEqDegree p b = mapDomainEqDegree p a + mapDomainEqDegree p c) :
    weight (fun v : elimInr dep => p ^ v.1.2) b =
      weight (fun v : elimInr dep => p ^ v.1.2) a + weight (fun v : elimInr dep => p ^ v.1.2) c := by
  rw [finsuppEqSum_5, finsuppEqSum_5, finsuppEqSum_5, h, ← Finset.sum_add_distrib]
  rfl

private theorem powBoundInProof_803 (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : ProjectiveVarietiesCondition dep}
    {u : elimInr dep}
    (hu : a u ≠ 0) : p ^ u.1.2 ≤ mapDomainEqDegree p a u.1.1 := by
  have h := le_weight_of_ne_zero' (fun v : elimInr dep => if v.1.1 = u.1.1 then p ^ v.1.2 else 0) hu
  simpa [mapDomainEqDegree] using h

private theorem finsuppEqSingle (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (v : elimInr dep) (l : ι) :
    mapDomainEqDegree p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  simp [mapDomainEqDegree, weight_single]

private theorem finsuppEqAdd_11 {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type}
    [Field K]
    {I a : ProjectiveVarietiesCondition dep} {v : elimInr dep} (ha : a ∈ (D p K I (X v)).support) :
    mapDomainEqDegree p (Finsupp.single v 1) = mapDomainEqDegree p a + mapDomainEqDegree p I := by
  obtain ⟨b, hb, e⟩ := addIdentity_12 ha
  rw [support_X, Finset.mem_singleton] at hb
  rwa [hb] at e

private def depMvPolynomial_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (elimInr dep)) :
    idealMvPowerSeries K dep →ₐ[K] MvPolynomial {v // v ∉ S} (idealMvPowerSeries K dep) :=
  ((killCompl (R := idealMvPowerSeries K dep) Subtype.val_injective).restrictScalars K).comp (isRelPrimeBind p dep K)

private theorem coeffEqMapDomain {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (elimInr dep)) (Q : idealMvPowerSeries K dep) (β : {v // v ∉ S} →₀ ℕ) :
    (depMvPolynomial_3 p K S Q).coeff β = D p K (β.mapDomain Subtype.val) Q :=
  killComplEqCoeff _ _ _

theorem coeffCMapDomainZero : PrimeMvPolynomialCondition_13 := by
  intro p _ K _ r n S hS
  classical
  refine ⟨depMvPolynomial_3 p K S, ⟨fun v hvImpl => ?_, fun v β hβ => ?_, fun Q y hQ β a ha => ?_⟩,
      coeffEqMapDomain S⟩
  · have hvSImpl : v ∈ S := by
      by_contra h
      exact hvImpl ⟨⟨v, h⟩, rfl⟩
    ext β : 1
    rw [coeffEqMapDomain, coeff_C]
    split_ifs with h0
    · subst h0
      rw [mapDomain_zero, depEqOne]
      rfl
    · by_contra hNeInProof
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hNeInProof
      obtain ⟨u, hu⟩ : ∃ u, β u ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (Finsupp.ext fun u => (h u).symm)
      have e := congrFun (finsuppEqAdd_11 (MvPolynomial.mem_support_iff.2 ha)) u.1.1.1
      have h1 := powBoundInProof_803 p (a := β.mapDomain Subtype.val) (u := u.1)
        (by rwa [mapDomain_apply_of_injective Subtype.val_injective])
      rw [finsuppEqSingle, Pi.add_apply] at e
      have hp := (Fact.out : p.Prime).one_lt
      split_ifs at e with ht
      · have hlt : v.1.2 < u.1.1.2 := by
          by_contra hle
          exact u.2 (hS v hvSImpl u.1 ht.symm (not_lt.1 hle))
        have := Nat.pow_lt_pow_right hp hlt
        omega
      · have : 0 < p ^ u.1.1.2 := Nat.pow_pos (by omega)
        omega
  · simp only [Function.Embedding.coe_subtype] at hβ ⊢
    rw [MvPolynomial.mem_support_iff, coeff_sub, coeffEqMapDomain] at hβ
    rw [← finsuppIdentity_6]
    by_cases hb : β = Finsupp.single v 1
    · subst hb
      rw [mapDomain_single, (finsuppIdentity_18 (p := p) (K := K) v.1 v.1).1 rfl, coeff_X] at hβ
      simp at hβ
    · have hX : (X v : MvPolynomial {v // v ∉ S} (idealMvPowerSeries K (depInProof r n))).coeff β = 0 := by
        rw [coeff_X]
        simp [Ne.symm hb]
      rw [hX, sub_zero] at hβ
      have hI : β.mapDomain Subtype.val ≠ Finsupp.single v.1 1 := by
        rw [← mapDomain_single]
        exact fun h => hb (mapDomain_injective Subtype.val_injective h)
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hβ
      have e := weightIdentity_2 p (finsuppEqAdd_11 (MvPolynomial.mem_support_iff.2 ha))
      rw [weight_single, smul_eq_mul, one_mul] at e
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [← constantCoeff_eq, constantCoeffEqCoeff, coeff_X] at ha
        simp [Ne.symm hI] at ha
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.2 ha0
      have h1 := le_weight_of_ne_zero' (fun v : elimInr (depInProof r n) => p ^ v.1.2)
          (Finsupp.mem_support_iff.1 hu)
      have : 0 < p ^ u.1.2 := Nat.pow_pos (Fact.out : p.Prime).pos
      beta_reduce at h1 e ⊢
      omega
  · simp only [Function.Embedding.coe_subtype]
    rw [coeffEqMapDomain] at ha
    obtain ⟨b, hb, e⟩ := addIdentity_12 ha
    rw [← finsuppIdentity_6, ← weightIdentity_2 p e]
    exact hQ b hb

end Arithmetic.WittCoordinateVanishing

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

private theorem fMemSupported {σ K : Type} [Field K] {S : Set σ} {y : σ} {F : MvPolynomial σ K}
    (hF : F ∈ supported K S) (h : ∀ a ∈ F.support, a y = 0) : F ∈ supported K (S \ {y}) := by
  classical
  rw [MvPolynomial.mem_supported] at hF ⊢
  intro x hx
  refine ⟨hF hx, fun hxy => ?_⟩
  rw [Set.mem_singleton_iff] at hxy
  subst hxy
  obtain ⟨a, ha, hxa⟩ := (mem_vars_iff_mem_support x).1 hx
  exact (Finsupp.mem_support_iff.1 hxa) (h a ha)

private theorem mulBoundInProof_249 {p : ℕ} [Fact p.Prime] {r n : ℕ} {v y : elimInr (depInProof r n)} (hvImpl : v.1.2 = 0)
    (hy : y.1.2 ≠ 0) : (p : ℝ) * natDegreeBound p v ≤ natDegreeBound p y := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  simp only [natDegreeBound, depInProof, hvImpl, zero_add, pow_one]
  rw [← mul_div_assoc, ← pow_two]
  gcongr
  all_goals first | exact hp | omega

private theorem finsuppSingleLe {p : ℕ} [Fact p.Prime] {r n : ℕ} {y : elimInr (depInProof r n)} {a : ProjectiveVarietiesCondition (depInProof r n)}
    (ha : a y ≠ 0) : natDegreeBound p y ≤ asIdealEqP p 1 a := by
  have h := mLeAdd (p := p) 1 (Finsupp.single y (a y)) (a.erase y)
  rw [Finsupp.single_add_erase, FinsuppWeightTheory.finsuppEqMul] at h
  have h1 : (1 : ℝ) ≤ a y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
  have h2 := FinsuppWeightTheory.valueNonneg_32 (p := p) (a.erase y)
  have h3 := valuePos_16 (p := p) y
  nlinarith

theorem dvdTwo : ArithmeticCondition_87 := by
  intro aevalEqPolynomial dvd two ext pow supportedInProof_3 arithmeticCondition_169 mulIdentity_16 p _ K _ _ _ r m S y Q c γ δ e hS hy hQ hδ hLe_74 he hp rangeInProof_117
  classical
  by_contra hnot
  let M : Submonoid (idealMvPowerSeries K (depInProof r (m + 1))) :=
    { carrier := {x | x ∈ supported K (S \ {y}) ∧ x ≠ 0}
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
      one_mem' := ⟨one_mem _, one_ne_zero⟩ }
  have hdisj : Disjoint (idealDep p (c + 2 * δ) Q : Set (idealMvPowerSeries K (depInProof r (m + 1)))) M :=
    Set.disjoint_left.2 fun x hx hAevalEqRange => hnot ⟨x, hx, hAevalEqRange.2, hAevalEqRange.1⟩
  obtain ⟨q, hq, hJq, hMStrictBound⟩ := Ideal.exists_le_prime_disjoint _ M hdisj
  have hout : ∀ x ∈ q, x ∈ supported K (S \ {y}) → x = 0 := fun x hx hxS => by
    by_contra h0
    exact Set.disjoint_left.1 hMStrictBound hx ⟨hxS, h0⟩
  obtain ⟨ρ, R, hρ, hR0Impl, hRS, hSupported, hDegreeLeMul⟩ := pow p K r m S Q c γ δ e hS hQ hδ hLe_74 he rangeInProof_117
  have hArithmeticConditionEqBy : ArithmeticCondition_40 p q (ρ * δ) R := by
    refine supportedInProof_3 p K r (m + 1) q Q R (c + δ) δ ρ hρ ?_ hSupported
    have hc : (c + δ + δ : ℝ) = c + 2 * δ := by ring
    rw [hc]
    exact hJq
  have factorialInProof_189 : R ∈ submoduleDep p _ K 1 (p * (ρ * δ)) := by
    set N := Sᶜ.ncard
    have key : γ * N.factorial * e ^ N ≤ p * δ :=
      calc γ * N.factorial * e ^ N ≤ (e * δ) * (N.factorial * e ^ N) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        _ = δ * (N.factorial * e ^ (N + 1)) := by ring
        _ ≤ δ * p := Nat.mul_le_mul_left _ hp
        _ = p * δ := by ring
    have keyImpl : γ * N.factorial * e ^ N * ρ ≤ p * (ρ * δ) :=
      calc γ * N.factorial * e ^ N * ρ ≤ p * δ * ρ := Nat.mul_le_mul_right _ key
        _ = p * (ρ * δ) := by ring
    have hFactorialEqKey : ((γ * N.factorial * e ^ N * ρ : ℕ) : ℝ) ≤ p * (ρ * δ) := by exact_mod_cast keyImpl
    exact depIffSupport.2 fun a ha => (depIffSupport.1 hDegreeLeMul a ha).trans hFactorialEqKey
  obtain ⟨F, hFirrImpl, hSubMemIdeal, hHFirr⟩ := arithmeticCondition_169 p K r (m + 1) q R (ρ * δ) hq hR0Impl factorialInProof_189 hArithmeticConditionEqBy
  have hF0 : F ≠ 0 := hFirrImpl.ne_zero
  have flatAlgebraMap : F ∈ supported K S := dvd _ K S F R hR0Impl hRS hSubMemIdeal
  have hNeInProof : F.support.Nonempty := Finset.nonempty_iff_ne_empty.2
      (mt MvPolynomial.support_eq_empty.1 hF0)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hIdealIdentity_2 : F ∈ q := by
    obtain ⟨a, ha⟩ := hNeInProof
    have h := hHFirr a ha 0 (by
      rw [FinsuppWeightTheory.depEqZero_3]
      exact div_nonneg (FinsuppWeightTheory.valueNonneg_32 a) hp0.le)
    rwa [depEqOne, Module.End.one_apply] at h
  obtain ⟨a, ha, hay⟩ : ∃ a ∈ F.support, a y ≠ 0 := by
    by_contra h
    push Not at h
    exact hF0 (hout F hIdealIdentity_2 (fMemSupported flatAlgebraMap h))
  obtain ⟨v, hv0Impl, hG0Impl⟩ := mulIdentity_16 p K r (m + 1) F hFirrImpl
  set G := D p K (Finsupp.single v 1) F with hG
  have hRangeNotMem : asIdealEqP p 1 (Finsupp.single v 1) = natDegreeBound p v := by
    rw [FinsuppWeightTheory.finsuppEqMul, Nat.cast_one, one_mul]
  have hGLeMul_2 : G ∈ q := by
    refine hHFirr a ha _ ?_
    rw [hRangeNotMem, le_div_iff₀ hp0, mul_comm]
    exact (mulBoundInProof_249 hv0Impl hy).trans (finsuppSingleLe hay)
  have hBallMembership_3 : G ∈ supported K S := aevalEqPolynomial p K r (m + 1) S hS _ F flatAlgebraMap
  have errInProof_15 : ¬ F ∣ G := by
    rintro ⟨H, hH⟩
    obtain ⟨a₁, ha₁, ht⟩ := Finset.exists_mem_eq_sup' hNeInProof (asIdealEqP p 1)
    have hIntermediateFieldIdentity_3 : F ∈ submoduleDep p _ K 1 (F.support.sup' hNeInProof (asIdealEqP p 1)) :=
      depIffSupport.2 fun b hb => Finset.le_sup' (asIdealEqP p 1) hb
    have hDetEqBy := depMembership (Finsupp.single v 1) hIntermediateFieldIdentity_3
    have hH0 : H ≠ 0 := by
      rintro rfl
      exact hG0Impl (by rw [hH, mul_zero])
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hH0)
    obtain ⟨d, hd, hle⟩ := (ext _ K (fun u => (1 : Fin r → ℝ) u.1.1 * natDegreeBound p u) F H a₁ ha₁ b hb).2
    change asIdealEqP p 1 a₁ + asIdealEqP p 1 b ≤ asIdealEqP p 1 d at hle
    rw [← hH] at hd
    have hdle := depIffSupport.1 hDetEqBy d hd
    rw [hRangeNotMem, ht] at hdle
    have := FinsuppWeightTheory.valueNonneg_32 (p := p) b
    have := valuePos_16 (p := p) v
    linarith
  obtain ⟨H, hHspan, hH0, hdropHyp⟩ := two _ K S y F G hFirrImpl flatAlgebraMap hBallMembership_3 errInProof_15
  have mvPolynomialEval_43 : H ∈ q := (Ideal.span_le.2 (by
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hIdealIdentity_2, hGLeMul_2⟩)) hHspan
  exact hH0 (hout H mvPolynomialEval_43 hdropHyp)

end Arithmetic.WittCoordinateVanishing

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

private def elimInr_61 (r m : ℕ) :
    ({v : elimInr (depInProof r (m + 1)) | v.1.2 = 0}ᶜ : Set (elimInr (depInProof r (m + 1)))) ≃ Fin r × Fin m where
  toFun v := (v.1.1.1, ⟨v.1.1.2 - 1, by
    have h₁ := v.1.2
    have h₂ : v.1.1.2 ≠ 0 := v.2
    simp only [depInProof] at h₁
    omega⟩)
  invFun x := ⟨⟨(x.1, x.2.1 + 1), by simp [depInProof]⟩, fun h => Nat.succ_ne_zero _ h⟩
  left_inv v := by
    obtain ⟨⟨⟨l, j⟩, hj⟩, hvImpl⟩ := v
    have h₂ : j ≠ 0 := hvImpl
    apply Subtype.ext
    apply Subtype.ext
    show (l, j - 1 + 1) = (l, j)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h₂)]
  right_inv x := by simp

private theorem elimInrEqMul (r m : ℕ) :
    ({v : elimInr (depInProof r (m + 1)) | v.1.2 = 0}ᶜ : Set (elimInr (depInProof r (m + 1)))).ncard = r * m := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (elimInr_61 r m), Nat.card_prod, Nat.card_fin,
      Nat.card_fin]

private theorem elimInrIdentity_10 (r m : ℕ) : ElimInrCondition {v : elimInr (depInProof r (m + 1)) | v.1.2 = 0} := by
  intro v hvImpl u _ hu
  simp only [Set.mem_ofPred_eq] at hvImpl ⊢
  omega

private theorem memOfPredEqSubtype {r m : ℕ} {S : Set (elimInr (depInProof r (m + 1)))} (hS : ElimInrCondition S)
    {y : elimInr (depInProof r (m + 1))}
    (hy : y.1.2 ≠ 0)
    (hmax : ∀ v ∈ S \ {v : elimInr (depInProof r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2) :
        ElimInrCondition (S \ {y}) := by
  intro v hvImpl u hu₁ hu₂
  refine ⟨hS v hvImpl.1 u hu₁ hu₂, ?_⟩
  rintro rfl
  have hvy : v.1.2 ≤ u.1.2 := hmax v ⟨hvImpl.1, by simp only [Set.mem_ofPred_eq]; omega⟩
  exact hvImpl.2 (Subtype.ext (Prod.ext hu₁.symm (le_antisymm hvy hu₂)))

private theorem supportedConditionIdentity (hdrop : PrimeIsAlgClosedCondition_5) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [IsAlgClosed K]
    [CharP K p] (r m : ℕ) (Q : idealMvPowerSeries K (depInProof r (m + 1))) (γ δ e : ℕ) (hγ : Q ∈ submoduleDep p _ K 1 γ)
        (hδ : 0 < δ)
    (hLe_74 : δ ≤ γ) (he : γ + 1 ≤ e * δ) (hp : (r * m).factorial * e ^ (r * m) ≤ p) :
    ∀ (n : ℕ) (S : Set (elimInr (depInProof r (m + 1)))) (c : ℝ), ElimInrCondition S → {v | v.1.2 = 0} ⊆ S →
      (S \ {v | v.1.2 = 0}).ncard = n → Sᶜ.ncard + n = r * m → SupportedCondition (idealDep p c Q) S →
      SupportedCondition (idealDep p (c + 2 * δ * n) Q) {v | v.1.2 = 0} := by
  intro n
  induction n with
  | zero =>
    intro S c _ hsub hn _ hHdropIdentity
    have hS : S = {v | v.1.2 = 0} :=
      le_antisymm (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero).mp hn)) hsub
    simpa [hS] using hHdropIdentity
  | succ n ih =>
    intro S c hS hsub hn hc hHdropIdentity
    classical
    have hfin : (S \ {v | v.1.2 = 0}).Finite := Set.toFinite _
    have hNeInProof : (S \ {v | v.1.2 = 0}).Nonempty := (Set.ncard_pos hfin).mp (by omega)
    obtain ⟨y, hyT, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun v => v.1.2)
        (hfin.toFinset_nonempty.mpr hNeInProof)
    rw [Set.Finite.mem_toFinset] at hyT
    have hy0 : y.1.2 ≠ 0 := hyT.2
    have hmax' : ∀ v ∈ S \ {v : elimInr (depInProof r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2 := fun v hvImpl =>
      hmax v ((Set.Finite.mem_toFinset hfin).mpr hvImpl)
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h] at he
      · exact h
    have hpk : Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p :=
      le_trans (Nat.mul_le_mul (Nat.factorial_le (by omega))
          (Nat.pow_le_pow_right he0 (by omega))) hp
    have hstepImpl := hdrop p K r m S y Q c γ δ e hS hy0 hγ hδ hLe_74 he hpk hHdropIdentity
    have hcardS := Set.ncard_add_ncard_compl S
    have hCardIdentity_42 := Set.ncard_add_ncard_compl (S \ {y})
    have hdiff : (S \ {y}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hyT.1
    have hSPos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨y, hyT.1⟩
    have hn' : ((S \ {y}) \ {v | v.1.2 = 0}).ncard = n := by
      rw [Set.sdiff_sdiff_comm, Set.ncard_sdiff_singleton_of_mem hyT, hn]
      rfl
    have h := ih (S \ {y}) (c + 2 * δ) (memOfPredEqSubtype hS hy0 hmax')
      (fun v hvImpl => ⟨hsub hvImpl, by rintro rfl; exact hy0 hvImpl⟩) hn' (by omega) hstepImpl
    have hc' : c + 2 * (δ : ℝ) * ((n + 1 : ℕ) : ℝ) = c + 2 * δ + 2 * δ * n := by
      push_cast
      ring
    rw [hc']
    exact h

theorem hdropHstart : ArithmeticCondition_84 := by
  intro hpowImpl hdrop p _ K _ _ _ r m Q γ δ e hQ hγ hδ hLe_74 he hp
  have hstart : SupportedCondition (idealDep p 0 Q) (Set.univ : Set (elimInr (depInProof r (m + 1)))) :=
    ⟨Q, Ideal.subset_span ⟨0, by simp [asIdealEqP], by rw [depEqOne]; rfl⟩,
        hQ, by simp [MvPolynomial.supported_univ]⟩
  have hHdropIdentity := supportedConditionIdentity hdrop p K r m Q γ δ e hγ hδ hLe_74 he hp (r * m) Set.univ 0
      (fun _ _ _ _ _ => trivial)
    (Set.subset_univ _) (by rw [← Set.compl_eq_univ_sdiff, elimInrEqMul]) (by simp) hstart
  obtain ⟨ρ, R, hρ, hR, hsupp, hmem, hdegImpl⟩ :=
    hpowImpl p K r m {v | v.1.2 = 0} Q (0 + 2 * δ * (r * m : ℕ)) γ δ e
        (elimInrIdentity_10 r m) hγ hδ hLe_74 he hHdropIdentity
  rw [elimInrEqMul] at hdegImpl
  have hc : (0 : ℝ) + 2 * δ * ((r * m : ℕ) : ℝ) + δ = (2 * (r * m) + 1) * δ := by
    push_cast
    ring
  rw [hc] at hmem
  exact ⟨ρ, R, hρ, hR, hsupp, hmem, hdegImpl⟩

end Arithmetic.WittCoordinateVanishing

end

end
