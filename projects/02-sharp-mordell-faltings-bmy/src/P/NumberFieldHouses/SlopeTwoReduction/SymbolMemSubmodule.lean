import P.NumberFieldHouses.SlopeTwoReduction.SymbolUse

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction.NumberFieldFinrankCondition_27
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]

theorem coeffIdentity_46 (x y : WittVector p S) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 :=
  WittVector.mul_coeff_zero x y

theorem coeffIdentity_4 (x : WittVector p S) (e : ℕ) : (x ^ e).coeff 0 = x.coeff 0 ^ e :=
  map_pow (WittVector.constantCoeff (p := p) (R := S)) x e

theorem coeffIdentity_362 (x : WittVector p S) : (-x).coeff 0 = -x.coeff 0 :=
  map_neg (WittVector.constantCoeff (p := p) (R := S)) x

theorem coeffIdentity_99 (x y : WittVector p S) : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 :=
  map_sub (WittVector.constantCoeff (p := p) (R := S)) x y

variable (hs : PrimeDepCondition_10) (hp : p ≠ 2)
include hs hp

theorem coeffIdentity_13 (x y : WittVector p S) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aeval ![x.coeff 0, y.coeff 0] (depInProof_6 p) :=
  ((hs p hp).2 S x y).1

theorem powerSeriesIdentity_3 (x y : WittVector p S) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 :=
  ((hs p hp).2 S x y).2.1

theorem coeffIdentity_146 (x y : WittVector p S) :
    (x - y).coeff 1 = x.coeff 1 - y.coeff 1 + aeval ![x.coeff 0, -y.coeff 0] (depInProof_6 p) := by
  rw [sub_eq_add_neg, coeffIdentity_13 hs hp, ((hs p hp).2 S y y).2.2, coeffIdentity_362, ← sub_eq_add_neg]

theorem powerSeriesIdentity_10 (x : WittVector p S) (e : ℕ) :
    (x ^ (e + 1)).coeff 1 = ((e + 1 : ℕ) : S) * (x.coeff 0 ^ p) ^ e * x.coeff 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, powerSeriesIdentity_3 hs hp, ih, coeffIdentity_4, ← pow_mul, mul_comm (e + 1) p, pow_mul]
    push_cast; ring

theorem coeffIdentity_2 [CharP S p] (u v L m : WittVector p S) (e : ℕ) :
    ((e + 1 : ℕ) : S) * u.coeff 0 ^ p * (L.coeff 0 ^ p) ^ e * addZeroUnfold L m =
      ((e + 1 : ℕ) : S) * (u * L ^ (e + 1) - v * m ^ (e + 1)).coeff 0 ^ p * m.coeff 1 -
        m.coeff 0 ^ p * (u * L ^ (e + 1) - v * m ^ (e + 1)).coeff 1 +
        m.coeff 0 ^ p * (L.coeff 0 ^ p) ^ (e + 1) * u.coeff 1 - (m.coeff 0 ^ p) ^ (e + 2) * v.coeff 1 +
        m.coeff 0 ^ p * aeval ![u.coeff 0 * L.coeff 0 ^ (e + 1), -(v.coeff 0 * m.coeff 0 ^ (e + 1))] (depInProof_6 p) := by
  have hpowImpl : ∀ (z : S) (k : ℕ), (z ^ k) ^ p = (z ^ p) ^ k := fun z k => by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [coeffIdentity_146 hs hp, powerSeriesIdentity_3 hs hp, powerSeriesIdentity_3 hs hp, powerSeriesIdentity_10 hs hp, powerSeriesIdentity_10 hs hp]
  simp only [coeffIdentity_99, coeffIdentity_46, coeffIdentity_4]
  rw [sub_pow_char, mul_pow, mul_pow, hpowImpl, hpowImpl]
  simp only [addZeroUnfold]
  ring

section ExpSymSubmoduleValuationSubringData
variable {ι : Type}
omit hs hp

instance instCharPInProof : CharP (ExpSymSubmoduleValuationSubringData p 2 ι) p := inferInstance

theorem symbolEqElimInr_2 (l : ι) :
    (symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 0 = X (⟨(l, 0), by norm_num⟩ : elimInr fun _ : ι => 2) := by
  simp [symbol, aevalIdentity]; rfl

theorem symbolEqElimInr (l : ι) :
    (symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 1 = X (⟨(l, 1), by norm_num⟩ : elimInr fun _ : ι => 2) := by
  simp [symbol, aevalIdentity]; rfl

theorem evalIdentity_112 (f : MvPolynomial ι ℤ) : mvPolynomialSubfield p 2 f = (symbol p 2 f).coeff 0 ^ p := by
  induction f using MvPolynomial.induction_on with
  | C z =>
    have h1 : ZMod.castHom (dvd_refl p) (ExpSymSubmoduleValuationSubringData p 2 ι) (z : ZMod p) ^ p =
        ZMod.castHom (dvd_refl p) (ExpSymSubmoduleValuationSubringData p 2 ι) (z : ZMod p) := by
      rw [← map_pow, ZMod.pow_card]
    rw [map_intCast] at h1
    have hw : (symbol p 2 (C z : MvPolynomial ι ℤ)).coeff 0 = (z : ExpSymSubmoduleValuationSubringData p 2 ι) := by
      rw [symbol, eval₂_C, Int.coe_castRingHom]
      exact map_intCast (WittVector.constantCoeff (p := p) (R := ExpSymSubmoduleValuationSubringData p 2 ι)) z
    rw [hw, h1]
    simp [mvPolynomialSubfield, grpOver]
  | add f g hf hg =>
    have hs : symbol p 2 (f + g) = symbol p 2 f + symbol p 2 g := eval₂_add _ _
    rw [mvPolynomialSubfield, map_add, map_add, ← mvPolynomialSubfield, ← mvPolynomialSubfield, hf, hg, hs, WittVector.add_coeff_zero, add_pow_char]
  | mul_X f l hf =>
    have hs : symbol p 2 (f * X l) = symbol p 2 f * symbol p 2 (X l) := eval₂_mul _ _
    rw [mvPolynomialSubfield, map_mul, map_mul, ← mvPolynomialSubfield, hf, hs, coeffIdentity_46, mul_pow, symbolEqElimInr_2]
    congr 1
    rw [map_X, grpOver, aeval_X]
    simp [aevalIdentity]
    rfl

theorem finsuppEqMul (ω : ι → ℝ) (v : elimInr fun _ : ι => 2) (k : ℕ) :
    asIdealEqP p ω (Finsupp.single v k) = k * (ω v.1.1 * natDegreeBound p v) := by
  simp [asIdealEqP, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem mvPolynomialMembership_6 {ω : ι → ℝ} {γ : ℝ} (v : elimInr fun _ : ι => 2) (k : ℕ) (h : k * (ω v.1.1 * natDegreeBound p v) ≤ γ) :
    (X v ^ k : ExpSymSubmoduleValuationSubringData p 2 ι) ∈ submoduleDep p _ (PrimeFieldClosure p) ω γ := by
  rw [depIffSupport]; intro a ha
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsuppEqMul]; exact h

theorem depMemSubmoduleDep_11 {ω : ι → ℝ} {γ : ℝ} (v : elimInr fun _ : ι => 2) (k : ℕ) (h : γ ≤ k * (ω v.1.1 * natDegreeBound p v)) :
    (X v ^ k : ExpSymSubmoduleValuationSubringData p 2 ι) ∈ submoduleDep_3 p _ (PrimeFieldClosure p) ω γ := by
  rw [depIffSupport_3]; intro a ha
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsuppEqMul]; exact h

theorem valueEqZero_133 (v : elimInr fun _ : ι => 2) (h : v.1.2 = 0) : natDegreeBound p v = 1 / p := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [natDegreeBound, h]; field_simp; ring

theorem idealLeOne_2 (v : elimInr fun _ : ι => 2) (h : v.1.2 = 1) : natDegreeBound p v = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [natDegreeBound, h]; field_simp

end ExpSymSubmoduleValuationSubringData

section Rel
variable {ι κ : Type}
omit hs hp

theorem symbolMemSubmodule_2 {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (i : κ) {Q : ExpSymSubmoduleValuationSubringData p 2 ι}
    (hQ : Q ∈ submoduleDep p _ (PrimeFieldClosure p) 1 k) : (symbol p 2 (ρ i)).coeff 0 ^ p * Q ∈ submoduleInProof_57 p 2 k ρ := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let v : elimInr fun _ : κ => 2 := ⟨(i, 0), by norm_num⟩
  have hd : (p : ℝ) * ((1 : κ → ℝ) v.1.1 * natDegreeBound p v) = 1 := by
    rw [valueEqZero_133 v rfl]; simp [hp]
  refine Submodule.mul_mem_mul ⟨X v ^ p, ⟨depMemSubmoduleDep_11 v p hd.ge, mvPolynomialMembership_6 v p (hd.le.trans (by exact_mod_cast hk))⟩,
    ?_⟩ hQ
  simp only [ev, AlgHom.toLinearMap_apply, map_pow]
  exact congrArg (· ^ p) (aeval_X _ _)

theorem symbolMemSubmodule {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (i : κ) {Q : ExpSymSubmoduleValuationSubringData p 2 ι}
    (hQ : Q ∈ submoduleDep p _ (PrimeFieldClosure p) 1 k) : (symbol p 2 (ρ i)).coeff 1 * Q ∈ submoduleInProof_57 p 2 k ρ := by
  let v : elimInr fun _ : κ => 2 := ⟨(i, 1), by norm_num⟩
  have hd : ((1 : ℕ) : ℝ) * ((1 : κ → ℝ) v.1.1 * natDegreeBound p v) = 1 := by rw [idealLeOne_2 v rfl]; simp
  refine Submodule.mul_mem_mul ⟨X v ^ 1, ⟨depMemSubmoduleDep_11 v 1 hd.ge, mvPolynomialMembership_6 v 1 (hd.le.trans (by exact_mod_cast hk))⟩,
    ?_⟩ hQ
  simp only [ev, AlgHom.toLinearMap_apply, map_pow, pow_one]
  exact aeval_X _ _
end Rel

end Arithmetic.Flat.SlopeTwoReduction.NumberFieldFinrankCondition_27
