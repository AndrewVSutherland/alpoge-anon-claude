import P.FixedDegreeWittMethod.WittVectorFiltrations.ArithmeticFixedDegreeCondition2

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector maximalIdealIdentity)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)

namespace ArithmeticFixedDegreeCondition_34

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem coeffEqZero_8 {Γ T : ℕ} {κ S : Type} [CommRing S]
    {P : idealMvPowerSeries S fun _ : κ => m + 1} (hP : P ∈ idealInProof_12 p m Γ T κ S) {I : ProjectiveVarietiesCondition fun _ : κ => m + 1}
    (hI : index p m Γ I ≤ T) : P.coeff I = 0 := by
  by_contra h
  exact absurd (hP I (mem_support_iff.2 h)) (not_lt.2 hI)

omit [Fact p.Prime] in
private theorem indexBound_3 {Γ : ℕ} {κ : Type} {I J : ProjectiveVarietiesCondition fun _ : κ => m + 1} (h : I ≤ J) :
    index p m Γ I ≤ index p m Γ J := by
  obtain ⟨D, rfl⟩ := le_iff_exists_add.mp h
  unfold index; rw [map_add]; exact Nat.le_add_right _ _

omit [Fact p.Prime] in
private theorem succPowLePowRightLe {κ : Type} [DecidableEq κ] {I J : ProjectiveVarietiesCondition fun _ : κ => m + 1} (h : I ≤ J)
    (l : κ) : mapDomainEqDegree p I l ≤ mapDomainEqDegree p J l := by
  obtain ⟨D, rfl⟩ := le_iff_exists_add.mp h
  unfold mapDomainEqDegree; rw [map_add]; exact Nat.le_add_right _ _

omit [Fact p.Prime] in
private theorem coeffMemDep {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (P P' : idealMvPowerSeries S fun _ : κ => m + 1) (J : ProjectiveVarietiesCondition fun _ : κ => m + 1) (𝔄 𝔅 : Submodule K S)
    (hP : ∀ I ≤ J, P.coeff I ∈ 𝔄) (hP' : ∀ I ≤ J, P'.coeff I ∈ 𝔅) : (P * P').coeff J ∈ 𝔄 * 𝔅 := by
  classical
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  exact Submodule.mul_mem_mul (hP _ (hq ▸ le_self_add)) (hP' _ (hq ▸ le_add_self))

private theorem evalIdentity_79 {A S ι : Type} [CommRing A] [CommRing S] (c : A →+* WittVector p S)
    (x y : Pt p ι S) (f : MvPolynomial ι A) (j : ℕ)
    (h : ∀ l, ∀ r ≤ j, (x l).coeff r = (y l).coeff r) :
    (eval₂ c x f).coeff j = (eval₂ c y f).coeff j := by
  have hxy : (⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ x) =
      ⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ y := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, WittVector.coeff_truncate]
    exact h l i (Nat.lt_succ_iff.mp i.2)
  have key : WittVector.truncate (j + 1) (eval₂ c x f) =
      WittVector.truncate (j + 1) (eval₂ c y f) := by
    rw [eval₂_comp_left, eval₂_comp_left, hxy]
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

private theorem aevalIdentityEqCoeff {K ι S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : Pt p ι S) (f : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j ≤ m) :
    ev K (fun _ : ι => m + 1) x ((mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => m + 1) K) f).coeff j) =
      (mvPolynomialWittVector p K x f).coeff j := by
  set φ := ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev (p := p) K (fun _ : ι => m + 1) x with hφ
  have hmapImpl : (WittVector.map (p := p) φ.toRingHom).comp
      (WittVector.map (algebraMap K (idealMvPowerSeries K fun _ : ι => m + 1))) =
        WittVector.map (p := p) (algebraMap K S) := by
    refine RingHom.ext fun a => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have h1 :
      φ ((mvPolynomialWittVector p K (ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.aevalIdentity p (fun _ : ι => m + 1) K) f).coeff j) =
      (WittVector.map (p := p) φ.toRingHom
        (mvPolynomialWittVector p K (ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.aevalIdentity p (fun _ : ι => m + 1) K) f)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  simp only [Arithmetic.WittVectorMethod.RationalPointInProof.mvPolynomialWittVector, coe_eval₂Hom]
  rw [eval₂_comp_left, hmapImpl]
  refine evalIdentity_79 _ _ _ f j fun l r hr => ?_
  simp only [Function.comp_apply, WittVector.map_coeff, ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.aevalIdentity,
    WittVector.coeff_mk]
  split
  · rw [hφ, ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev]
    exact MvPolynomial.aeval_X _ _
  · omega

private theorem aevalIdentityEqAdd_3 {K ι ν S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : Pt p ι S) (ρ : ν → MvPolynomial ι (WittVector p K)) (M : MatrixCoeffCarrier K (m + 1) ν) :
    ev K (fun _ : ι => m + 1) x
        (ev K (fun _ : ν => m + 1) (fun i => mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => m + 1) K) (ρ i)) M) =
      ev K (fun _ : ν => m + 1) (fun i => mvPolynomialWittVector p K x (ρ i)) M := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  simp only [AlgHom.comp_apply, ev, aeval_X]
  exact aevalIdentityEqCoeff x (ρ v.1.1) (Nat.lt_succ_iff.mp v.2)

end ArithmeticFixedDegreeCondition_34

open ArithmeticFixedDegreeCondition_34 in
theorem matrixDependentCoeffMap : ArithmeticFixedDegreeCondition_13 → PrimeCharPCondition_67 →
    ArithmeticFixedDegreeCondition_17 → ArithmeticFixedDegreeCondition_14 → ArithmeticFixedDegreeCondition_34 := by
  intro hVal hIso hdInProof hJI hSLImpl hSub p _ m Γ t c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w I hΓ hk hT hρ hQ hvan hx hu hg
    hI htwImpl
  obtain ⟨E, hE, hmem⟩ := hvan
  set z := wittVectorEval p m x g with hz
  set U := (mvPolynomialWittVector p K z (matrixDependent ρ)).coeff 0 ^ (E * p ^ m) with hU
  obtain ⟨V, hV, hVU⟩ := hJI hSLImpl hSub p m Γ c k T E K S σ ν η ρ x g w hΓ hk hT hE hρ hx hu hg
  have hN : wittVectorEval_3 p m x g Q = ev K _ z Q := rfl
  set 𝔐 := submoduleInProof_57 p K (m + 1) k (fun i : ν => mvPolynomialWittVector p K x (ρ i)) *
    submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ) with hAddIdentity_49
  let W' : Submodule K (idealMvPowerSeries S fun _ : σ ⊕ ν => m + 1) :=
    { carrier := {P | ∀ J, index p m Γ J ≤ T → ∑ i, mapDomainEqDegree p J (Sum.inr i) + p ^ m ≤ t * p ^ m →
        P.coeff J ∈ 𝔐}
      add_mem' := fun ha hb J h1 h2 => by rw [AddMonoidAlgebra.coeff_add]; exact 𝔐.add_mem (ha J h1 h2) (hb J h1 h2)
      zero_mem' := fun J _ _ => by rw [AddMonoidAlgebra.coeff_zero]; exact 𝔐.zero_mem
      smul_mem' := fun a P hP J h1 h2 => by rw [MvPolynomial.coeff_smul]; exact 𝔐.smul_mem a (hP J h1 h2) }
  have hAddBound_17 : ∀ P ∈ idealInProof_12 p m Γ T (σ ⊕ ν) S, P ∈ W' := fun P hP J h1 _ => by
    rw [coeffEqZero_8 hP h1]; exact 𝔐.zero_mem
  obtain ⟨-, -, hIInProof, -⟩ := hSLImpl p K (m + 1) η S w
  have hjj : submoduleInProof_17 p K (m + 1) w ((c + k + 1) * (c + k + 2) ^ 5 : ℕ) *
      submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ) ≤ submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ) := by
    have : (((c + k + 2) ^ 6 : ℕ) : ℝ) =
        (((c + k + 1) * (c + k + 2) ^ 5 : ℕ) : ℝ) + (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
      push_cast; ring
    rw [this]
    exact Submodule.mul_le.2 fun a ha b hb => hIInProof _ _ a b ha hb
  have honeImpl : submoduleInProof_57 p K (m + 1) k (fun i : ν => mvPolynomialWittVector p K x (ρ i)) ≤
      submoduleInProof_57 p K (m + 1) k (fun i : ν => mvPolynomialWittVector p K x (ρ i)) * ⊤ := by
    intro a ha; simpa using Submodule.mul_mem_mul ha (Submodule.mem_top (x := (1 : S)))
  have htermImpl : ∀ M ∈ submoduleDep_3 p (fun _ : ν => m + 1) K 1 (t : ℝ) ⊓ submoduleDep p (fun _ : ν => m + 1) K 1 k,
      ∀ B ∈ submoduleDep p (fun _ : σ ⊕ ν => m + 1) K 1 k,
      V * ev K _ z (ev K (fun _ : ν => m + 1)
        (fun i => mvPolynomialWittVector p K (aevalIdentity p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) M * B) ∈ W' := by
    intro M hM B hB
    rw [map_mul, aevalIdentityEqAdd_3]
    set A := ev K _ (fun i => WittVector.map C (mvPolynomialWittVector p K x (ρ i)) +
      aevalIdentity p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M
    have hH := hVal hSub p m Γ c k T K S σ ν η ρ x g w M hΓ hg
    have hsplit : V * (ev K _ (fun i => mvPolynomialWittVector p K z (ρ i)) M * ev K _ z B) =
        A * (V * ev K _ z B) +
          (ev K _ (fun i => mvPolynomialWittVector p K z (ρ i)) M - A) * (V * ev K _ z B) := by ring
    rw [hsplit]
    refine W'.add_mem ?_ (hAddBound_17 _ (Ideal.mul_mem_right _ _ hH))
    intro J hJImpl hJt
    have h1 := coeffMemDep (m := m) A (V * ev K _ z B) J
      (submoduleInProof_57 p K (m + 1) k (fun i : ν => mvPolynomialWittVector p K x (ρ i)))
      (submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ))
      (fun I' hI' => hIso p m t k K S σ ν _ M I' hM
        (le_trans (Nat.add_le_add_right (Finset.sum_le_sum fun i _ => succPowLePowRightLe hI' _) _) hJt))
      (fun I' hI' => hjj (coeffMemDep (m := m) V (ev K _ z B) I' _ _
        (fun I'' hLhs => hV I'' ((indexBound_3 hLhs).trans ((indexBound_3 hI').trans hJImpl)))
        (fun I'' hLhs => hdInProof hSLImpl hSub p m Γ c k T K S σ ν η ρ x g w B I'' hΓ hk hT hx hg hB
          ((indexBound_3 hLhs).trans ((indexBound_3 hI').trans hJImpl)))))
    exact h1
  have hallImpl : ∀ P ∈ maximalIdealIdentity p K (m + 1) (t : ℝ) k
      (fun i => mvPolynomialWittVector p K (aevalIdentity p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) * submoduleDep p _ K 1 k,
      V * ev K _ z P ∈ W' := by
    intro P hP
    refine Submodule.mul_induction_on hP (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · obtain ⟨M, hM, rfl⟩ := ha
      exact htermImpl M hM b hb
    · rw [map_add, mul_add]; exact W'.add_mem ha hb
  have hJ0Impl : ev K _ z ((mvPolynomialWittVector p K (aevalIdentity p (fun _ : σ ⊕ ν => m + 1) K) (matrixDependent ρ)).coeff 0) =
      (mvPolynomialWittVector p K z (matrixDependent ρ)).coeff 0 := aevalIdentityEqCoeff z _ (Nat.zero_le _)
  have hfin : V * U * wittVectorEval_3 p m x g Q ∈ W' := by
    have := hallImpl _ hmem
    rwa [map_mul, map_pow, hJ0Impl, ← hU, ← hN, ← mul_assoc] at this
  have hrestImpl : (V * U - 1) * wittVectorEval_3 p m x g Q ∈ W' :=
    hAddBound_17 _ (Ideal.mul_mem_right _ _ hVU)
  have := W'.sub_mem hfin hrestImpl
  rw [show V * U * wittVectorEval_3 p m x g Q - (V * U - 1) * wittVectorEval_3 p m x g Q =
    wittVectorEval_3 p m x g Q by ring] at this
  exact this I hI htwImpl

end Arithmetic.FixedDegree
