import P.AbcPolynomialMethod.NumberFieldAtomBounds.NumberFieldPrimeCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.MvPolynomialCastRingHom
import P.AbcPolynomialMethod.NullSpaceVanishing.DepHJ

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeDepCondition_4

variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem unfoldExactsLe {T T' : Finset ι} (h : T ⊆ T') (l : ι) : valuationLtOne_2 T l ≤ valuationLtOne_2 T' l := by
  unfold valuationLtOne_2
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [DecidableEq ι] in
theorem submoduleDepBound_6 {dep : ι → ℕ} {y : Pt p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l)
    {θ : ℝ} :
    submoduleDep_4 dep K y ω θ ≤ submoduleDep_4 dep K y ω' θ :=
  fun _ hQ => depIffSupport_5.2 fun a ha => lt_of_lt_of_le (depIffSupport_5.1 hQ a ha) (supportIdentitySumLeSumLe h a)

theorem submoduleDepIdentity [Fintype ι] {dep : ι → ℕ} {y y' : Pt p ι K} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) :
    submoduleDep_4 dep K y (valuationLtOne_2 T) θ = submoduleDep_4 dep K y' (valuationLtOne_2 T) θ := by
  refine depIdentity_11 fun l hl => DepWittVectorTheory.wittVectorIffCoeff.2 fun i hi => h l ?_ i hi
  by_contra h'
  exact hl (by simp [valuationLtOne_2, h'])

end PrimeDepCondition_4

open PrimeDepCondition_4 in
theorem depInProof_46 : PrimeDepCondition_4 := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [submoduleDepIdentity h]
  exact submoduleDepBound_6 (unfoldExactsLe hT)

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial ConstantTuple

namespace PrimeMvPolynomialCondition_14
variable {ι : Type} [Fintype ι] {n : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] in
theorem mvPolynomialEval_10 [DecidableEq ι] {T : Finset ι} {m : ℕ} {σ : Type}
    {u : σ → WittVector p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n))}
    {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, WittVectorDegrees.AnalyticAtCondition
        (depInProof_4 p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) n T) γ m (u i))
    {P : MvPolynomial σ (WittVectorSubfieldCarrier p)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) n T) (e * γ) m
        (eval₂ (WittVector.map C) u P) := by
  classical
  rw [eval₂_eq]
  refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun a ha => ?_
  have hprodImpl : ∀ s : Finset σ, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) n T)
      (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WittVectorDegrees.AnalyticAtCondition.ackMembership
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).of_eqImpl (by push_cast; ring)
  have hc : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) n T) 0 m
      (WittVector.map C (P.coeff a)) :=
    fun j _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact WittVectorDegrees.mvPolynomialMembership _ _
  refine (hc.mul (hprodImpl a.support)).mono (SigDepTheory.monotoneDep (p := p)) ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem subfieldMemSubmoduleDep_16 {κ : Type} [Fintype κ] (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) {k : ℕ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (hn : 0 < n) (B : ProjectiveVarietiesCondition (fun _ : κ => n)) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) (evalWittVector p n ρ) (monomial B 1) ∈
      submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) 1 (k * asIdealEqP p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p)
      (m + 1) Finset.univ) 1 m
      (aevalIdentity p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) l) := fun l => by
    have h := depMembership_3 (p := p) (dep := fun _ : ι => m + 1) (K := ResidueGeometry.PrimeFieldClosure p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) (m + 1) Finset.univ)
      ((k : ℕ) : ℤ) m
      (evalWittVector p (m + 1) ρ c) := fun c => by
    have h := mvPolynomialEval_10 zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : ResidueGeometry.PrimeFieldClosure p)) ∈ submoduleDep p (fun _ : κ => m + 1) (ResidueGeometry.PrimeFieldClosure p) 1
      (asIdealEqP p 1 B) := by
    refine depIffSupport.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact SigDepTheory.depMemSubmoduleDep (fun _ => le_rfl) hz hA

end PrimeMvPolynomialCondition_14

theorem mvPolynomialSubfield_4 : PrimeMvPolynomialCondition_14 := by
  intro ι κ _ _ n s k p _ ρ pl hn hk hρ
  constructor
  · intro j _
    have h1 : (X (pl j) : MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p)).totalDegree ≤ k := by
      rw [totalDegree_X]
      exact hk
    exact supIdentity_7 (grpOverMemDep hn _ h1)
  · intro B
    exact supIdentity_7 (PrimeMvPolynomialCondition_14.subfieldMemSubmoduleDep_16 ρ hρ hn B)

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial ConstantTuple
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

namespace CardPrimeCondition_7

theorem qMemSubmoduleDep_7 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → WittVectorSubfieldCarrier p} {q : submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N} (x₀ : submoduleInProof_6 (IhCases ι V))
    (l : List (submoduleInProof_6 (IhCases ι V)))
    (h0 : q ∈ submoduleDep_8 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ submoduleDep_8 p dep N y w) :
        q ∈ submoduleDep_8 p dep N y (submoduleInProof_6.submoduleInProof_45 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ submoduleDep_8 p dep N y a ⊓ submoduleDep_8 p dep N y (submoduleInProof_6.submoduleInProof_45 x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw =>
        hl w (List.mem_cons_of_mem _ hw)⟩

variable {ι κ : Type} {m s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem addBound_177 : ∀ t : subgroupInProof ι κ Unit s, subgroupInProof_11 ι κ Unit (m + 1) s t ≤ m + 1 := by
  intro t
  unfold subgroupInProof_11
  split <;> omega

theorem depInl [Fintype ι] [Fintype κ] (i : Fin s) (y : Pt p (subgroupInProof ι κ Unit s) (ResidueGeometry.PrimeFieldClosure p))
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) = y (.inl l)) (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_10 (subgroupInProof_11 ι κ Unit (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (m + 1) (subgroupInProof_10 κ i) y) (-1) m
      (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i l) := by
  have hm := depMembership_9 (dep := subgroupInProof_11 ι κ Unit (m + 1) s) (K := ResidueGeometry.PrimeFieldClosure p) (n := m + 1)
      (subgroupInProof_10 κ i)
    y (.inl l : subgroupInProof ι κ Unit s) (show m < subgroupInProof_11 ι κ Unit (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := depMembership_9 (dep := subgroupInProof_11 ι κ Unit (m + 1) s) (K := ResidueGeometry.PrimeFieldClosure p) (n := m + 1)
      (subgroupInProof_10 κ i)
    y (.inr (.inr (.inr (.inl (i, l)))) : subgroupInProof ι κ Unit s)
    (show m < subgroupInProof_11 ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  simp only [RenameXSupportMonomialSubsetTheory.inlMembership_3, RenameXSupportMonomialSubsetTheory.inrMembership_4, ↓reduceIte] at hm hc
  have e1 : -(p : ℤ) ^ (m + 1 - subgroupInProof_11 ι κ Unit (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - subgroupInProof_11 ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) =
      -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  have key : totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i l =
      (aevalIdentity p (subgroupInProof_11 ι κ Unit (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (.inl l) -
          Pt.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit (m + 1) s)) y (.inl l)) -
        (aevalIdentity p (subgroupInProof_11 ι κ Unit (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (.inr (.inr (.inr (.inl (i, l))))) -
          Pt.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit (m + 1) s)) y
            (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [totalDegreeLeAeval, subgroupSubfield, Pt.map, hy]
    abel
  rw [key]
  exact RenameXSupportMonomialSubsetTheory.subEqAddNeg_2 hm hc

theorem valuesInProof_2 [Fintype ι] [Fintype κ] (n : ℕ) (z : ι → WittVectorSubfieldCarrier p)
    (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (traceEnd ι n s k + 1)) (l : ι) :
    valuesInProof (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
      valuesInProof (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inl l) := by
  simp [valuesInProof, Pt.valuationBound_3, elimTraceEnd_2, subgroupInProof_11]

end CardPrimeCondition_7

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open MvPolynomial NumberField modularFormCard

namespace NumberFieldMvPolynomialCondition_24

variable {F : Type} [Field F] [NumberField F]

theorem houseLeExp_2 {Q : ℕ} {J : ℝ} {c : 𝓞 F} (hQ : 0 < Q) (h : (Q : ℝ) * varLocalHeight c ≤ J) :
    house (c : F) ≤ Real.exp (J / Q) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 : varLocalHeight c ≤ J / Q := by
    rw [le_div_iff₀ hQ']
    linarith [mul_comm (Q : ℝ) (varLocalHeight c)]
  have h2 : (0 : ℝ) < max 1 (house (c : F)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc house (c : F) ≤ max 1 (house (c : F)) := le_max_right _ _
    _ = Real.exp (varLocalHeight c) := (Real.exp_log h2).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.mpr h1

theorem houseEqN_2 (n : ℕ) : house (n : F) = n := by
  have h := house_intCast (K := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  simp

theorem supportLeTotalDegree {R ι : Type} [CommSemiring R] [Fintype ι] {k : ℕ} (ρ : MvPolynomial ι R)
    (hι : Fintype.card ι ≤ k) (hsum : ∀ d ∈ ρ.support, ∑ i, d i ≤ k) : ρ.support.card ≤
        (k + 1) ^ k := by
  classical
  calc ρ.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun d : ι →₀ ℕ => (⇑d : ι → ℕ))
        · intro d hd
          simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range] at hd ⊢
          intro i
          have h1 : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => Nat.zero_le (d j))
              (Finset.mem_univ i)
          have h2 := hsum d hd
          omega
        · intro a _ b _ h
          exact DFunLike.coe_injective h
    _ = (k + 1) ^ Fintype.card ι := by simp [Fintype.card_piFinset]
    _ ≤ (k + 1) ^ k := Nat.pow_le_pow_right (by omega) hι

end NumberFieldMvPolynomialCondition_24

open NumberFieldMvPolynomialCondition_24 in
theorem leTransMulNonneg_2 : NumberFieldMvPolynomialCondition_24 := by
  intro F _ _ ι _ k Q B J ρ x hι hQ hx hS
  obtain ⟨hdegImpl, hc⟩ := hS
  have hJImpl : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (modularFormCard.valueNonneg_7 _)) (hc 0)
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hsum : ∀ d ∈ ρ.support, ∑ i, d i ≤ k := fun d hd => by
    have h := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    omega
  have hmono : ∀ d ∈ ρ.support, ((∏ i, x i ^ d i : ℕ) : ℝ) ≤ ((B : ℝ) + 1) ^ k := by
    intro d hd
    push_cast
    calc ∏ i, ((x i : ℝ)) ^ (d i) ≤ ∏ i, ((B : ℝ) + 1) ^ (d i) := by
          gcongr with i
          have h' : ((x i : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hx i
          linarith
      _ = ((B : ℝ) + 1) ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ ((B : ℝ) + 1) ^ k := pow_le_pow_right₀ (by linarith) (hsum d hd)
  have hcard := supportLeTotalDegree ρ hι hsum
  have hvImpl : house ((eval (fun m => (x m : 𝓞 F)) ρ : 𝓞 F) : F) ≤
      ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by
    have he : ((eval (fun m => (x m : 𝓞 F)) ρ : 𝓞 F) : F) =
        ∑ d ∈ ρ.support, ((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F)) := by
      rw [eval_eq']
      push_cast
      rfl
    rw [he]
    calc house (∑ d ∈ ρ.support, ((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F)))
        ≤ ∑ d ∈ ρ.support, house (((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F))) :=
          house_sum_le_sum_house _ _
      _ ≤ ∑ d ∈ ρ.support, Real.exp (J / Q) * ((B : ℝ) + 1) ^ k := by
          apply Finset.sum_le_sum
          intro d hd
          refine (house_mul_le _ _).trans ?_
          rw [houseEqN_2]
          exact mul_le_mul (houseLeExp_2 hQ (hc d)) (hmono d hd) (Nat.cast_nonneg _)
              (Real.exp_pos _).le
      _ = (ρ.support.card : ℝ) * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) ^ k * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
      _ = ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by ring
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ ((B : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h3 : (1 : ℝ) ≤ Real.exp (J / Q) := Real.one_le_exp (div_nonneg hJImpl (Nat.cast_nonneg Q))
  have hM1 : 1 ≤ ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have differentiableOnEqExp : varLocalHeight (eval (fun m => (x m : 𝓞 F)) ρ) ≤
      Real.log (((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q)) := by
    unfold varLocalHeight
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hM1 hvImpl)
  have n1 : ((k : ℝ) + 1) ^ k ≠ 0 := by positivity
  have n2Impl : ((B : ℝ) + 1) ^ k ≠ 0 := by positivity
  have hNeInProof_7 : ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k ≠ 0 := mul_ne_zero n1 n2Impl
  have toNNRealSubmodule : Real.exp (J / Q) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.log_mul hNeInProof_7 toNNRealSubmodule, Real.log_mul n1 n2Impl, Real.log_pow, Real.log_pow, Real.log_exp] at differentiableOnEqExp
  have powBoundInProof_3 : ((B : ℝ) + 2) ≠ 0 := by positivity
  have addLePow : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.log_mul powBoundInProof_3 addLePow]
  have la : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lb : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lc : Real.log ((B : ℝ) + 1) ≤ Real.log ((B : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
  nlinarith [mul_nonneg hk0Impl (sub_nonneg.2 lc), la, lb, lc]

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField ConstantTuple

namespace NumberFieldPrimeCondition_12

theorem prodEqSum_4 {ι R : Type} [Fintype ι] [CommMonoid R] (q : R) (e d : ι → ℕ)
    (x : ι → R)
    (D : ℕ) (hD : ∑ i, e i * d i ≤ D) :
    q ^ D * ∏ i, x i ^ d i = q ^ (D - ∑ i, e i * d i) * ∏ i, (q ^ e i * x i) ^ d i := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hD]

theorem isUnitInProof_11 {p : ℕ} [Fact p.Prime] {q : ℕ} (hq : q.Prime) (hpq : p ≠ q) :
    IsUnit (q : WittVectorSubfieldCarrier p) := by
  have : CharP (ResidueGeometry.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResidueGeometry.PrimeFieldClosure p)).injective p
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h0 : (q : WittVectorSubfieldCarrier p).coeff 0 = (q : ResidueGeometry.PrimeFieldClosure p) :=
    map_natCast (WittVector.constantCoeff (p := p) (R := ResidueGeometry.PrimeFieldClosure p)) q
  rw [h0, Ne, CharP.cast_eq_zero_iff (ResidueGeometry.PrimeFieldClosure p) p]
  exact fun h => hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out) hq).mp h)

theorem wittVectorFrobenius_4 {p : ℕ} [Fact p.Prime] (q a m : ℕ) (x : WittVectorSubfieldCarrier p) :
    (q : WittVectorSubfieldCarrier p) ^ a * (⇑(WittVector.frobenius (p := p) (R := ResidueGeometry.PrimeFieldClosure p)))^[m] x =
      (⇑(WittVector.frobenius (p := p) (R := ResidueGeometry.PrimeFieldClosure p)))^[m] ((q : WittVectorSubfieldCarrier p) ^ a * x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_mul,
                   map_pow, map_natCast]

theorem evalIff_16 {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] {p : ℕ}
    [Fact p.Prime]
    (σ : 𝓞 F →+* WittVectorSubfieldCarrier p) (q : ℕ) (hq : IsUnit (q : WittVectorSubfieldCarrier p)) (hq0Impl : (q : F) ≠ 0) (y : ι → 𝓞 F)
    (e : ι → ℕ)
    (z : ι → WittVectorSubfieldCarrier p) (P : MvPolynomial ι (𝓞 F))
    (hP : aeval (fun l => (y l : F) / (q : F) ^ e l) P = 0)
    (hz : ∀ l, (q : WittVectorSubfieldCarrier p) ^ e l * z l = σ (y l)) : eval z (MvPolynomial.map σ P) = 0 := by
  have hW : ∀ d ∈ P.support, ∑ i, e i * d i ≤ P.support.sup fun d => ∑ i, e i * d i :=
    fun d hd => Finset.le_sup (f := fun d : ι →₀ ℕ => ∑ i, e i * d i) hd
  set D : ℕ := P.support.sup fun d => ∑ i, e i * d i with denInProof_12
  set N : 𝓞 F := ∑ d ∈ P.support, P.coeff d *
      ((q : 𝓞 F) ^ (D - ∑ i, e i * d i) * ∏ i, y i ^ d i) with hXIdentity_2
  have hN : N = 0 := by
    have h1 : algebraMap (𝓞 F) F N = (q : F) ^ D * aeval
        (fun l => (y l : F) / (q : F) ^ e l) P := by
      rw [aeval_def, eval₂_eq', Finset.mul_sum, hXIdentity_2, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [mul_left_comm ((q : F) ^ D), prodEqSum_4 (q : F) e d _ D (hW d hd)]
      have hy : ∀ i, (q : F) ^ e i * ((y i : F) / (q : F) ^ e i) = y i :=
        fun i => mul_div_cancel₀ _ (pow_ne_zero _ hq0Impl)
      simp only [hy, map_mul, map_pow, map_natCast, map_prod, RingOfIntegers.coe_eq_algebraMap]
    have h2 : algebraMap (𝓞 F) F N = 0 := by rw [h1, hP, mul_zero]
    exact RingOfIntegers.coe_eq_zero_iff.mp h2
  have hσ : (q : WittVectorSubfieldCarrier p) ^ D * eval z (MvPolynomial.map σ P) = σ N := by
    rw [eval_map, eval₂_eq', Finset.mul_sum, hXIdentity_2, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [mul_left_comm ((q : WittVectorSubfieldCarrier p) ^ D), prodEqSum_4 (q : WittVectorSubfieldCarrier p) e d z D (hW d hd)]
    simp only [hz, map_mul, map_pow, map_natCast, map_prod]
  rw [hN, map_zero] at hσ
  exact ((hq.pow D).mul_right_eq_zero).mp hσ

theorem evalIdentity_240 {R S ι : Type} [CommRing R] [CommRing S] (σ : R →+* S) (g : ι → ℕ)
    (P : MvPolynomial ι R) :
    eval (fun m => (g m : S)) (MvPolynomial.map σ P) = σ (eval (fun m => (g m : R)) P) := by
  rw [eval_map]
  have h := eval₂_comp_left σ (RingHom.id R) (fun m => (g m : R)) P
  simp only [RingHom.comp_id, Function.comp_def, map_natCast] at h
  exact h.symm

end NumberFieldPrimeCondition_12

open NumberFieldPrimeCondition_12 in
theorem castNeZeroNeZero : NumberFieldPrimeCondition_12 := by
  intro F _ _ ι κ _ _ n s k p _ σ q pl y e ρ z hq hpq hρ hz
  have hq0Impl : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun v l => ?_, fun c => evalIff_16 σ q (isUnitInProof_11 hq hpq) hq0Impl y e z (ρ c)
      (hρ c) hz⟩
  rw [valuesInProof, Pt.valuationBound_3, wittVectorFrobenius_4]
  congr 1
  rcases v with _ | i | ⟨i, g⟩
  · simp [elimTraceEnd_2, elimTraceEnd, elimTraceEnd_3]
  · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hz m
    · simp [elimTraceEnd_2, elimTraceEnd, elimTraceEnd_3]
    · exact hz _
    · simp only [elimTraceEnd_2, elimTraceEnd, elimTraceEnd_3]
      split_ifs
      · exact hz m
      · simp
    · simp [elimTraceEnd_2, elimTraceEnd, elimTraceEnd_3]
  · simp only [elimTraceEnd_3, pow_zero, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _ <;>
      simp [elimTraceEnd_2, elimTraceEnd, apply_ite σ, -eval_map, evalIdentity_240]

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2

end

end
