import P.NumberFieldAbc.HasseDerivatives.IsPoint
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WeightedTotalDegreeMemVars

section

noncomputable section
namespace Arithmetic.V.WittTaylorExpansion
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.FinitePlaceCoreTheory
open Arithmetic.WittVectorMethod.Core (ModelInProof)

namespace FiltrationWeightTheory

section Tower
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B) (κ : FrameTopSideSideData Φ B s)

end Tower

section Weight
variable (p : ℕ)

def depInProof_2 {ι : Type} {dep : ι → ℕ} (a : ProjectiveVarietiesCondition dep) : ℤ :=
  Finsupp.weight (fun v : elimInr dep => (p : ℤ) ^ v.1.2) a

theorem depIdentity_37 {ι : Type} {dep : ι → ℕ} (a b : ProjectiveVarietiesCondition dep) :
    depInProof_2 p (a + b) = depInProof_2 p a + depInProof_2 p b := map_add _ _ _

theorem depEqZero_6 {ι : Type} {dep : ι → ℕ} : depInProof_2 p (0 : ProjectiveVarietiesCondition dep) = 0 := map_zero _

variable [Fact p.Prime]

theorem powEqFinsupp {ι : Type} (n : ℕ) (a : ProjectiveVarietiesCondition fun _ : ι => n) :
    asIdealEqP p 1 a * (p : ℝ) ^ n = p * (depInProof_2 p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, depInProof_2, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Finset.mul_sum,
    nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply, one_mul, natDegreeBound]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem finsuppIff {ι : Type} {n : ℕ} (hn : 0 < n) (a : ProjectiveVarietiesCondition fun _ : ι => n) (k : ℝ) :
    asIdealEqP p 1 a ≤ k ↔ (depInProof_2 p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := powEqFinsupp p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (depInProof_2 p a : ℝ) = asIdealEqP p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le, fun h =>
      le_of_mul_le_mul_right h (pow_pos hp m)⟩

theorem depMemSubmoduleDep_3 {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) :
    (C c : idealMvPowerSeries K dep) ∈ submoduleDep p dep K 1 0 := by
  classical
  rw [depIffSupport]
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]; exact (map_zero _).le
  · exact absurd rfl ha
end Weight

section Filtration
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {Φ ι κ : Type} (n : ℕ) (N : ℝ)

def addSubgroupInProof_28 (x : ℤ) : AddSubgroup (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ submoduleDep p _ K 1 (N * asIdealEqP p 1 J) ∧
    (x < depInProof_2 p a → (G.coeff J).coeff a = 0)}
  zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩
  add_mem' := fun {G H} hG hH J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]; exact add_mem (hG J a).1 (hH J a).1
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, (hG J a).2 h, (hH J a).2 h, add_zero]
  neg_mem' := fun {G} hG J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
    · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero]

variable {p n N}

theorem addSubgroupMembership_9 {h : idealMvPowerSeries K fun _ : Φ => n} (hh : h ∈ submoduleDep p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ addSubgroupInProof_28 p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hJImpl
  · rw [coeff_C]
    split_ifs with ha
    · subst hJImpl ha
      refine ⟨by simpa [asIdealEqP] using hh, fun h => ?_⟩
      rw [depEqZero_6] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

theorem mvPolynomialMemAddSubgroup {P : idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : κ => n}
    (hP : ∀ J, P.coeff J ∈ submoduleDep p _ K 1 (N * asIdealEqP p 1 J)) :
    (MvPolynomial.map C P : idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ addSubgroupInProof_28 p
        n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [depEqZero_6]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem addSubgroupMembership_5 (v : elimInr fun _ : ι => n) :
    (C (X v) : idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ addSubgroupInProof_28 p n N
        ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hJImpl
  · subst hJImpl
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [asIdealEqP] using depMemSubmoduleDep_3 p (1 : K),
        fun h => absurd h (by subst ha; simp [depInProof_2, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

variable (p n N) in
def addSubgroupLeRfl : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  F := addSubgroupInProof_28 p n N
  one := by simpa using addSubgroupMembership_9 (ι := ι) (κ := κ) (N := N) (depMemSubmoduleDep_3 p (1 : K)) le_rfl
  mul := by
    classical
    intro x y G H hG hH J a
    rw [coeff_mul, coeff_sum]
    refine ⟨sum_mem fun q hq => ?_, fun h => Finset.sum_eq_zero fun q hq => ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun r _ => ?_
      have hJImpl := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have := mulMemDep (hG q.1 r.1).1 (hH q.2 r.2).1
      rwa [← mul_add, ← mLeAdd, hJImpl] at this
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, depIdentity_37] at h
      rcases lt_or_ge x (depInProof_2 p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]

theorem monotoneInProof_15 : Monotone (addSubgroupLeRfl (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩

theorem algebraMapMembership_8 (c : K) :
    algebraMap K (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈
        (addSubgroupLeRfl p n N).F 0 := by
  have : algebraMap K (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c =
      C (C (C c)) := rfl
  rw [this]
  exact addSubgroupMembership_9 (depMemSubmoduleDep_3 p c) le_rfl

theorem powMembership_3 {S : Type} [CommRing S] (Ψ : WittVectorDegrees.MulCompatibleAddSubgroups S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) :
    a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration

section Universal
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B)
  (κ : FrameTopSideSideData Φ B s) (n : ℕ)

end Universal

section Clear
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {γ Φ B : Type} [Fintype Φ] {s : ℕ}
  (𝓜 : ModelInProof γ s Φ B) (κ : FrameTopSideSideData Φ B s)

end Clear

end FiltrationWeightTheory
end Arithmetic.V.WittTaylorExpansion

end

end

section

noncomputable section
namespace Arithmetic.V.WittTaylorExpansion
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.FinitePlaceCoreTheory
open Arithmetic.WittVectorMethod.Core (ModelInProof rowInProof)

namespace ModelIdealCondition_3
open FiltrationWeightTheory

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B)

theorem isPointGt {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : IsPointInProof 𝓜 c T Θ v) :
    IsPointInProof 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, derivationInProof_2 (fun g => f (c g)) (fun i => f (T i)) P = f (derivationInProof_2 c T P) := fun P => by
    rw [derivationInProof_2, derivationInProof_2, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, evalDerivation (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (evalDerivation c T Θ a) :=
      fun a => by
    rw [evalDerivation, evalDerivation, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero],
      fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem wittVectorGt {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : AevalCondition_2 I c) : AevalCondition_2 I fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _

end Main

section Trunc
variable (p : ℕ) [Fact p.Prime]

theorem depEqMvPolynomial {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (Q : idealMvPowerSeries K dep) :
    ev K dep (aevalIdentity p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (aevalIdentity p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, DepWittVectorTheory.aevalIdentityEqZero (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem depIdentity_5 {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : Pt p ι S)
    (Q : idealMvPowerSeries K dep) : ev K dep (Pt.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (subfieldIdentity (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def idealInProof_13 : Ideal (idealMvPowerSeries S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ asIdealEqP p 1 J})

abbrev IdealCarrier : Type := idealMvPowerSeries S (fun _ : Fin s => n) ⧸ idealInProof_13 p S s n t

def idealCarrier : Pt p (Fin s) (IdealCarrier p S s n t) := Pt.map (Ideal.Quotient.mk _) (aevalIdentity p _ S)

def wittVectorIdealCarrier : WittVector p S →+* WittVector p (IdealCarrier p S s n t) :=
  WittVector.map (algebraMap S _)

variable {p S s n t}

theorem idealCarrierEqIdeal {K : Type} [CommRing K] [Algebra K S] (Q : idealMvPowerSeries K fun _ : Fin s => n) :
    ev K _ (idealCarrier p S s n t) Q = Ideal.Quotient.mk _
        (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← depEqMvPolynomial p]
  exact (subfieldIdentity (Ideal.Quotient.mkₐ K (idealInProof_13 p S s n t)) (aevalIdentity p _ S) Q).symm

theorem idealEqAlgebraMap (x : S) : Ideal.Quotient.mk (idealInProof_13 p S s n t) (C x) =
    algebraMap S (IdealCarrier p S s n t) x := rfl

theorem coeffIdentity_18 {P P' : idealMvPowerSeries S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (idealInProof_13 p S s n t) P = Ideal.Quotient.mk _ P')
    {J : ProjectiveVarietiesCondition fun _ : Fin s => n}
    (hJImpl : asIdealEqP p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, idealInProof_13, mem_ideal_span_monomial_image] at h
  by_contra hNeInProof
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 hNeInProof)
  have : asIdealEqP p 1 J' ≤ asIdealEqP p 1 J := by
    rw [← add_tsub_cancel_of_le hle, mLeAdd]
    exact le_add_of_nonneg_right (degreeNonneg (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ asIdealEqP p 1 J' := hJ'
  linarith
end Trunc

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
  {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : FrameTopSideSideData Φ B s)

def wittVectorEval_2 {A : Type} [CommRing A] [Algebra K A]
    (ρ : Pt p Φ (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : Fin s => n))
    (w : Pt p Φ A) (ε : Pt p (Fin s) A) : Pt p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : elimInr (fun _ : Fin s => n) =>
      (ε x.1.1).coeff x.1.2) (ρ f)

end Main

end ModelIdealCondition_3

end Arithmetic.V.WittTaylorExpansion

end

end
