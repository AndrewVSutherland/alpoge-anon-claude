import P.NumberFieldAbc.RelativeForm.Height
import P.NumberFieldAbc.RelativeForm.MLePow

noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)

section hijInProof
variable {k : Type} [Field k] {d : ℕ} (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)

def matrixInProof_672 : Matrix (Fin d) (Fin d) k := Matrix.of fun i l =>
  if i ∈ Finset.univ.map 𝓛.e then (if i = l then 1 else 0)
  else derivationInProof_2 c a (pderiv (.inr l) (𝓛.R i))

theorem aevalIdentity_15 (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    aeval a (subst c P) = derivationInProof_2 c a P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp [subst, derivationInProof_2]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [derivationInProof_2]

theorem pderivEqAeval_2 (l : Fin d) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C z => simp [subst]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul, map_add, Derivation.leibniz, smul_eq_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [pderiv_X, Pi.single_apply, apply_ite (aeval _)]

theorem aevalIdentity_44 (i l : Fin d) :
    aeval a (pderiv l (subst c (𝓛.R i))) = derivationInProof_2 c a (pderiv (.inr l) (𝓛.R i)) := by
  rw [pderivEqAeval_2, aevalIdentity_15]

theorem injectiveMatrix_26 (h : LamAevalCondition 𝓛 c a) :
    Function.Injective (matrixInProof_672 𝓛 c a).mulVecLin := by
  unfold LamAevalCondition AevalPderivCondition at h
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  refine h.2 w (fun l hl => ?_) (fun i hi => ?_)
  · have hl' := congrFun hw l
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matrixInProof_672, Matrix.of_apply,
      hl, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      Pi.zero_apply] at hl'
    exact hl'
  · have hi' := congrFun hw i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matrixInProof_672, Matrix.of_apply,
      hi, ↓reduceIte, Pi.zero_apply] at hi'
    rw [← hi']
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [aevalIdentity_44, mul_comm]

end hijInProof

theorem basisCard : ArithmeticRelativeFormCondition_2 := by
  intro k _ d 𝓛 c a h
  have hs :=
    LinearMap.injective_iff_surjective.mp (injectiveMatrix_26 𝓛 c a h)
  choose v hvImpl using fun b : Fin 𝓛.s => hs (Pi.single (𝓛.e b) 1)
  refine ⟨v, fun i j => ?_, fun b i hi => ?_⟩
  · have hij' := congrFun (hvImpl i) (𝓛.e j)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matrixInProof_672, Matrix.of_apply,
      Finset.mem_map_of_mem 𝓛.e (Finset.mem_univ j), ↓reduceIte, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ] at hij'
    rw [hij']
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [𝓛.e.injective.ne (Ne.symm hij), hij]
  · have hNeInProof : i ≠ 𝓛.e b := fun h' =>
      hi (h' ▸ Finset.mem_map_of_mem 𝓛.e (Finset.mem_univ b))
    have hb := congrFun (hvImpl b) i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matrixInProof_672, Matrix.of_apply,
      hi, ↓reduceIte] at hb
    simp [hb, hNeInProof]

end Arithmetic.RelativeForm

end

noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial Arithmetic.V.EffectiveForm
open PowerSeries (constantCoeff coeff X_pow_dvd_iff X_dvd_iff coeff_X_pow_mul'
  coeff_zero_eq_constantCoeff_apply coeff_mk)

namespace MvPolynomialAevalCondition_18

theorem eDvdAeval {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S] (e : S)
    {x y : σ → S}
    (h : ∀ l, e ∣ x l - y l) (p : MvPolynomial σ R) : e ∣ aeval x p - aeval y p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have hpq : aeval x (p + q) - aeval y (p + q) =
        (aeval x p - aeval y p) + (aeval x q - aeval y q) := by
      simp only [map_add]; ring
    rw [hpq]
    exact dvd_add hp hq
  | mul_X p n hp =>
    have hpn : aeval x (p * X n) - aeval y (p * X n) =
        (aeval x p - aeval y p) * x n + aeval y p * (x n - y n) := by
      simp only [map_mul, aeval_X]; ring
    rw [hpn]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (h n) _)

theorem aevalIdentity_123 {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype σ]
    (x h : σ → S)
    (n : σ) : ∑ l, h l * aeval x (pderiv l (X n : MvPolynomial σ R)) = h n := by
  classical
  rw [Finset.sum_eq_single n (fun l _ hl => by rw [pderiv_X_of_ne (Ne.symm hl), map_zero, mul_zero])
    (fun hn => absurd (Finset.mem_univ n) hn)]
  rw [pderiv_X_self, map_one, mul_one]

theorem powDvdAeval {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype σ] (e : S)
    (x h : σ → S) (hh : ∀ l, e ∣ h l) (p : MvPolynomial σ R) :
    e ^ 2 ∣ aeval (x + h) p - aeval x p - ∑ l, h l * aeval x (pderiv l p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have hpq : aeval (x + h) (p + q) - aeval x (p + q) - ∑ l, h l * aeval x (pderiv l (p + q)) =
        (aeval (x + h) p - aeval x p - ∑ l, h l * aeval x (pderiv l p)) +
        (aeval (x + h) q - aeval x q - ∑ l, h l * aeval x (pderiv l q)) := by
      simp only [map_add, mul_add, Finset.sum_add_distrib]; ring
    rw [hpq]
    exact dvd_add hp hq
  | mul_X p n hp =>
    have hsum : ∑ l, h l * aeval x (pderiv l (p * X n)) =
        (∑ l, h l * aeval x (pderiv l p)) * x n + aeval x p * h n := by
      rw [← aevalIdentity_123 (R := R) x h n, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [pderiv_mul, map_add, map_mul, aeval_X]
      ring
    have hpn : aeval (x + h) (p * X n) - aeval x (p * X n) - ∑ l,
        h l * aeval x (pderiv l (p * X n)) =
        (aeval (x + h) p - aeval x p - ∑ l, h l * aeval x (pderiv l p)) * x n +
        (aeval (x + h) p - aeval x p) * h n := by
      rw [hsum]
      simp only [map_mul, aeval_X, Pi.add_apply]
      ring
    rw [hpn]
    refine dvd_add (dvd_mul_of_dvd_left hp _) ?_
    rw [sq]
    refine mul_dvd_mul ?_ (hh n)
    exact eDvdAeval e (fun l => by simpa using hh l) p

theorem powerSeriesEqMvPolynomial_2 {k σ : Type} [CommRing k] (x : σ → PowerSeries k)
    (p : MvPolynomial σ k) :
    constantCoeff (aeval x p) = aeval (fun l => constantCoeff (x l)) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1

theorem aevalIdentity_30 {k ι : Type} [Field k] [Fintype ι] {T : Finset ι} {ρ : ι → MvPolynomial ι k}
    {a : ι → k}
    (ha : AevalPderivCondition T ρ a) (c : ι → k) : ∃ δ : ι → k, ∀ i ∉ T, ∑ l, δ l * aeval a (pderiv l (ρ i)) =
        c i := by
  classical
  let M : Matrix {i // i ∉ T} {l // l ∉ T} k := Matrix.of fun i l => aeval a (pderiv (l : ι) (ρ i))
  let ext : ({l // l ∉ T} → k) → ι → k := fun w l => if hl : l ∈ T then 0 else w ⟨l, hl⟩
  have fIdentity : ∀ w l, l ∈ T → ext w l = 0 := fun w l hl => by simp [ext, hl]
  have hsum : ∀ w (i : {i // i ∉ T}), ∑ l, ext w l * aeval a (pderiv l (ρ i)) = (M.mulVec w) i := by
    intro w i
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
      Finset.sum_eq_zero (fun l _ => by rw [fIdentity w l l.2, zero_mul]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [ext, M, l.2, mul_comm]
  have hdetImpl : M.det ≠ 0 := by
    intro hdetImpl
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetImpl
    have hvImpl : ext w = 0 := ha.2 (ext w) (fIdentity w) fun i hi => by rw [hsum w ⟨i, hi⟩, hw]; rfl
    exact hw0 (funext fun l => by simpa [ext, l.2] using congrFun hvImpl l)
  obtain ⟨w, hw⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdetImpl))) fun i => c i
  exact ⟨ext w, fun i hi => by rw [hsum w ⟨i, hi⟩, hw]⟩

theorem polynomialIdentity_2 {k ι : Type} [Field k] [Fintype ι] {T : Finset ι} {ρ : ι → MvPolynomial ι k}
    {a : ι → k}
    (ha : AevalPderivCondition T ρ a) {m : ℕ} (hm : 0 < m) (x : ι → PowerSeries k)
    (hx0 : ∀ l, constantCoeff (x l) = a l)
    (hx : ∀ i ∉ T, PowerSeries.X ^ m ∣ aeval x (ρ i)) : ∃ y : ι → PowerSeries k,
        (∀ l, PowerSeries.X ^ m ∣ y l - x l) ∧
      (∀ l, constantCoeff (y l) = a l) ∧ ∀ i ∉ T, PowerSeries.X ^ (m + 1) ∣ aeval y (ρ i) := by
  obtain ⟨δ, hδ⟩ := aevalIdentity_30 ha fun i => -coeff m (aeval x (ρ i))
  have hxa : (fun l => constantCoeff (x l)) = a := funext hx0
  refine ⟨x + fun l => PowerSeries.C (δ l) * PowerSeries.X ^ m, fun l => ?_, fun l => ?_,
      fun i hi => ?_⟩
  · simp only [Pi.add_apply, add_sub_cancel_left]
    exact dvd_mul_left _ _
  · simp [hx0, hm.ne']
  · obtain ⟨A, hA⟩ := hx i hi
    obtain ⟨E, hE⟩ := powDvdAeval (PowerSeries.X ^ m) x
        (fun l => PowerSeries.C (δ l) * PowerSeries.X ^ m) (fun l => dvd_mul_left _ _) (ρ i)
    have key : aeval (x + fun l => PowerSeries.C (δ l) * PowerSeries.X ^ m) (ρ i) =
        PowerSeries.X ^ m * (A + ∑ l, PowerSeries.C (δ l) * aeval x
            (pderiv l (ρ i)) + PowerSeries.X ^ m * E) := by
      rw [sub_sub, sub_eq_iff_eq_add] at hE
      rw [hE, hA, mul_add, mul_add, Finset.mul_sum]
      have hs : ∑ l, PowerSeries.C (δ l) * PowerSeries.X ^ m * aeval x (pderiv l (ρ i)) =
          ∑ l, PowerSeries.X ^ m * (PowerSeries.C (δ l) * aeval x (pderiv l (ρ i))) :=
        Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      ring
    have hCNotMemAdjoin : constantCoeff A = coeff m (aeval x (ρ i)) := by
      rw [hA, coeff_X_pow_mul']
      simp
    rw [key, pow_succ]
    refine mul_dvd_mul_left _ (X_dvd_iff.mpr ?_)
    simp only [map_add, map_sum, map_mul, PowerSeries.constantCoeff_C, powerSeriesEqMvPolynomial_2, hxa,
        hCNotMemAdjoin, hδ i hi, map_pow,
      PowerSeries.constantCoeff_X, zero_pow hm.ne', zero_mul, add_zero]
    ring

end MvPolynomialAevalCondition_18

open MvPolynomialAevalCondition_18 in
theorem hstepPowerSeries : MvPolynomialAevalCondition_18 := by
  intro k ι _ _ T ρ a u ha hu
  have hstepImpl : ∀ (n : ℕ) (x : ι → PowerSeries k),
      ((∀ l, constantCoeff (x l) = a l) ∧ ∀ i ∉ T, PowerSeries.X ^ (n + 2) ∣ aeval x (ρ i)) →
      ∃ y : ι → PowerSeries k, ((∀ l, constantCoeff (y l) = a l) ∧ ∀ i ∉ T,
          PowerSeries.X ^ (n + 3) ∣ aeval y (ρ i)) ∧
        ∀ l, PowerSeries.X ^ (n + 2) ∣ y l - x l := fun n x hx => by
    obtain ⟨y, h1, h2, h3⟩ := polynomialIdentity_2 ha (m := n + 2) (by omega) x hx.1 hx.2
    exact ⟨y, ⟨h2, h3⟩, h1⟩
  choose! next hnext using hstepImpl
  let x0 : ι → PowerSeries k := (fun l => PowerSeries.C (a l)) + fun l =>
      PowerSeries.C (u l) * PowerSeries.X
  have h0 : (∀ l, constantCoeff (x0 l) = a l) ∧ ∀ i ∉ T,
      PowerSeries.X ^ (0 + 2) ∣ aeval x0 (ρ i) := by
    refine ⟨fun l => by simp [x0], fun i hi => ?_⟩
    obtain ⟨E, hE⟩ := powDvdAeval (PowerSeries.X : PowerSeries k)
        (fun l => PowerSeries.C (a l)) (fun l => PowerSeries.C (u l) * PowerSeries.X)
      (fun l => dvd_mul_left _ _) (ρ i)
    have hC : ∀ p : MvPolynomial ι k, aeval (fun l => PowerSeries.C (a l)) p =
        PowerSeries.C (aeval a p) :=
      fun p => MvPolynomial.aeval_algebraMap_apply (R := k) (A := k) (B := PowerSeries k) a p
    have hs : ∑ l, PowerSeries.C (u l) * PowerSeries.X * aeval (fun l => PowerSeries.C (a l))
        (pderiv l (ρ i)) = 0 := by
      simp_rw [hC]
      rw [show ∑ l, PowerSeries.C (u l) * PowerSeries.X * PowerSeries.C (aeval a (pderiv l (ρ i))) =
          PowerSeries.X * PowerSeries.C (∑ l, u l * aeval a (pderiv l (ρ i))) by
        rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring, hu i hi, map_zero, mul_zero]
    rw [hC, ha.1 i hi, map_zero, hs, sub_zero, sub_zero] at hE
    exact ⟨E, hE⟩
  let s : ℕ → ι → PowerSeries k := fun n => Nat.rec x0 (fun n x => next n x) n
  have hs : ∀ n, (∀ l, constantCoeff (s n l) = a l) ∧ ∀ i ∉ T,
      PowerSeries.X ^ (n + 2) ∣ aeval (s n) (ρ i) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact (hnext n (s n) ih).1
  have hsucc : ∀ n l, PowerSeries.X ^ (n + 2) ∣ s (n + 1) l - s n l :=
      fun n => (hnext n (s n) (hs n)).2
  have hcoeff : ∀ j n l, j ≤ n → coeff j (s n l) = coeff j (s j l) := by
    intro j n l hjn
    induction n, hjn using Nat.le_induction with
    | base => rfl
    | succ n hjn ih =>
      rw [← ih]
      have h := X_pow_dvd_iff.mp (hsucc n l) j (by omega)
      rwa [map_sub, sub_eq_zero] at h
  let γ : ι → PowerSeries k := fun l => PowerSeries.mk fun j => coeff j (s j l)
  have hγ : ∀ n l, PowerSeries.X ^ (n + 1) ∣ γ l - s n l :=
      fun n l => X_pow_dvd_iff.mpr fun j hj => by
    rw [map_sub, coeff_mk, hcoeff j n l (by omega), sub_self]
  refine ⟨γ, fun l => ⟨?_, ?_⟩, fun i hi => ?_⟩
  · rw [coeff_mk]
    simp [s, x0]
  · rw [coeff_mk]
    have h := X_pow_dvd_iff.mp (hsucc 0 l) 1 (by omega)
    rw [map_sub, sub_eq_zero] at h
    rw [show (1 : ℕ) = 0 + 1 from rfl, h]
    simp [s, x0]
  · ext n
    have h1 := eDvdAeval _ (hγ n) (ρ i)
    have h2 := dvd_trans (pow_dvd_pow PowerSeries.X (Nat.le_succ (n + 1))) ((hs n).2 i hi)
    have h3 := X_pow_dvd_iff.mp (by simpa using dvd_add h1 h2) n (Nat.lt_succ_self n)
    simpa using h3

end Arithmetic.RelativeForm

end

noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.One Arithmetic.AllDegreesForm
  Arithmetic.AllDegreesForm.UniformVojtaSteps
open AbcStatement (ht)

namespace NumberFieldFinrankCondition_24

theorem valueNonneg_2 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem oneLeHeight {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) : 1 ≤
    heightImpl c := by
  unfold heightImpl
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => valueNonneg_2 (c k)]

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Arithmetic.V.EffectiveForm.Bounded g P)
    (hg : g ≤ g') :
    Arithmetic.V.EffectiveForm.Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem sizeBound_2 {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 : IsAlgClosedCharZeroCondition_2 σ r} {g g' : ℕ}
    (h : 𝓛.CardNatAbsCondition g)
    (hg : g ≤ g') : 𝓛.CardNatAbsCondition g' :=
  ⟨h.1.trans hg, fun i => boundedDegree (h.2.1 i) hg, fun i => boundedDegree (h.2.2 i) hg⟩

theorem arithmeticOne {σ K : Type} [Field K] [NumberField K] {e e' : ℕ} {r r' : ℝ} {t : σ → K}
    (h : MvPolynomialAevalCondition_2 e r t) (he : e ≤ e') (hr : r ≤ r') : MvPolynomialAevalCondition_2 e' r' t := by
  obtain ⟨H, hH, hdegImpl, hc, logHeightLeFinrank⟩ := h
  exact ⟨H, hH, hdegImpl.trans he, fun α => (hc α).trans hr, logHeightLeFinrank⟩

theorem xNeZeroTotalDegreeX {K : Type} [Field K] [NumberField K] {s e : ℕ} {r : ℝ}
    {t : Fin s → K} (i : Fin s)
    (hi : t i = 0) (he : 1 ≤ e) (hr : 0 ≤ r) : MvPolynomialAevalCondition_2 e r t := by
  classical
  refine ⟨X i, X_ne_zero i, by rw [totalDegree_X]; exact he, fun α => ?_, by simp [hi]⟩
  rw [coeff_X]
  split_ifs <;> simp [AbcStatement.ht, Height.logHeight₁_one, Height.logHeight₁_zero, hr]

theorem linearIndependentRow {k : Type} [Field k] {d : ℕ} {𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0}
    {c : 𝓛.γ → k}
    {a : Fin d → k} {v : Matrix (Fin 𝓛.s) (Fin d) k} (hvImpl : UnivDerivationCondition 𝓛 c a v) :
        LinearIndependent k v.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h0 := congrFun hg (𝓛.e j)
  simp only [Matrix.row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hvImpl.1, Pi.zero_apply] at h0
  simpa using h0

theorem subBound_2 {J A C : ℝ} {n s : ℕ} (hs : 0 < s) (hJ0Impl : 0 ≤ J) (hvImpl : J / (n + 2) ≤ A)
    (hC : 2 * (n + 2) * C ≤ J) : J / ((2 * (n + 2) : ℕ) : ℝ) ≤ s * A - C := by
  have hA0Impl : 0 ≤ A := le_trans (div_nonneg hJ0Impl (by positivity)) hvImpl
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsA : A ≤ s * A := le_mul_of_one_le_left hA0Impl hs1
  have hExpBound_9 : J / (n + 2) = J / (2 * (n + 2)) + J / (2 * (n + 2)) := by
    field_simp; ring
  have hCLeSetoidSmul : C ≤ J / (2 * (n + 2)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  linarith

theorem sumLePow_15 {ι : Type} [Fintype ι] (h : ι → ℝ) {C d : ℕ} {J : ℝ}
    (htermImpl : ∀ i, h i ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) (hcard : Fintype.card ι ≤ 2 * C)
    (hC : 6 ≤ C)
    (hD : 16 * d ^ 2 ≤ C) (hJImpl : 1 ≤ J) : ∑ i, h i ≤ ((C ^ 3 : ℕ) : ℝ) * J := by
  have hC' : (6 : ℝ) ≤ C := by exact_mod_cast hC
  have hD' : 16 * (d : ℝ) ^ 2 ≤ C := by exact_mod_cast hD
  have hcardImpl : (Fintype.card ι : ℝ) ≤ 2 * C := by exact_mod_cast hcard
  have hM0Impl : 0 ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C := by
    have : (0 : ℝ) ≤ J + 1 := by linarith
    positivity
  have h1 : (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * C * J / 8 :=
    calc (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * (C / 16) * (2 * J) := by
          gcongr
          · linarith
          · linarith
      _ = C * C * J / 8 := by ring
  have h2 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 * J := by
    have hC3 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 := by
      have : (0 : ℝ) ≤ (C : ℝ) ^ 2 := by positivity
      nlinarith
    nlinarith
  have h3 : 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1)) ≤ 2 * C * (C * C * J / 8) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  push_cast
  calc ∑ i, h i ≤ ∑ _i : ι, ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) :=
        Finset.sum_le_sum fun i _ => htermImpl i
    _ = (Fintype.card ι : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := mul_le_mul_of_nonneg_right hcardImpl hM0Impl
    _ ≤ (C : ℝ) ^ 3 * J := by nlinarith

theorem mulLeAdd_46 {G Q M : ℕ} {H S J : ℝ} (hG : G ≤ 2 ^ 2 ^ M) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (hJImpl : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (G : ℝ) * H ≤ J / (Q + 1) := by
  have h1 : (((Q + 1) * G : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by
    exact_mod_cast addLePow_22 hG
  push_cast at h1 hJImpl
  rw [le_div_iff₀ (by positivity)]
  calc (G : ℝ) * H * (Q + 1) = ((Q : ℝ) + 1) * G * H := by ring
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * H := mul_le_mul_of_nonneg_right h1 hH
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * (H + S) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ J := hJImpl

theorem oneLePowLeMulOfOneLeRightLe {Q M : ℕ} {H S J : ℝ} (hH : 1 ≤ H) (hS : 0 ≤ S)
    (hJImpl : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (M : ℝ) ≤ J ∧ 1 ≤ J := by
  have hP : (M : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast mLePow Q M
  have hP1 : (1 : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hle : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) * (H + S) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  exact ⟨by linarith, by linarith⟩

end NumberFieldFinrankCondition_24

theorem hsizePowBound : AbcRelativeFixedDegreeCondition_2 := by
  intro hSLImpl hSubmoduleLeM hTB supportCoeff_37 factorialInProof_190 hCLeH_2 hGLeMul withTopInProof_4 htraceInProof k F _ _ _ _ _ d n L Q x₀ 𝓛 c hd hx0 hx1 hsize ofPowerSeriesInProof
      hs hL hContradiction
    hJImpl
  have toAffineInProof_5 : 6 ≤ factorialInProof_3 d := NumberFieldFinrankCondition_24.unfoldFactorialLe d
  have carrierInProof_16 : 16 * d ^ 2 ≤ factorialInProof_3 d := NumberFieldFinrankCondition_24.powBoundInProof_191 d
  have hMC : 4 * (n + 2) * factorialInProof_3 d ≤ factorialInProof_18 d n L := (NumberFieldFinrankCondition_24.addBound_61 d n L).2
  have hS0 : 0 ≤ logFinrank (2 ^ 2 ^ factorialInProof_18 d n L) k := le_trans zero_le_one ((hSLImpl k).2 _).1
  obtain ⟨argumentInProof_8, hJ1⟩ := NumberFieldFinrankCondition_24.oneLePowLeMulOfOneLeRightLe (NumberFieldFinrankCondition_24.oneLeHeight c) hS0 hJImpl
  have hJ0Impl : 0 ≤ ht x₀ := by linarith
  by_cases hz : ∃ i, lmulCharpoly k d x₀ (𝓛.e i) = 0
  · obtain ⟨i, hi⟩ := hz
    exact NumberFieldFinrankCondition_24.xNeZeroTotalDegreeX (t := lmulCharpoly k d x₀ ∘ 𝓛.e) i hi Nat.one_le_two_pow
      (div_nonneg hJ0Impl (by positivity))
  simp only [not_exists] at hz
  obtain ⟨v, hvImpl⟩ := hTB k d 𝓛 c _ ofPowerSeriesInProof
  obtain ⟨N, ξ, hN, hξ, hSphereMembership⟩ := withTopInProof_4 d
  have hg1 : 2 ^ 2 ^ L ≤ max (2 ^ 2 ^ L) (factorialInProof_3 d) := le_max_left _ _
  have hg2 : factorialInProof_3 d ≤ max (2 ^ 2 ^ L) (factorialInProof_3 d) := le_max_right _ _
  have hsize' := NumberFieldFinrankCondition_24.sizeBound_2 hsize hg1
  rcases supportCoeff_37 d k d _ N 𝓛 c _ v ξ le_rfl hsize' ofPowerSeriesInProof hvImpl fun i =>
      NumberFieldFinrankCondition_24.boundedDegree (hξ i) hg2 with
    hrel | hHeightOneSpectrumAsIdeal
  ·
    have hlev := NumberFieldFinrankCondition_24.maxLePow_8 hSubmoduleLeM d n L
    exact NumberFieldFinrankCondition_24.arithmeticOne hrel hlev
      (NumberFieldFinrankCondition_24.mulLeAdd_46 hlev (by linarith [NumberFieldFinrankCondition_24.oneLeHeight c]) hS0 hJImpl)
  have hG := hSphereMembership k F x₀ 𝓛.s v hd hx0 hx1 (NumberFieldFinrankCondition_24.linearIndependentRow hvImpl) hHeightOneSpectrumAsIdeal
  obtain ⟨r, renameInProof_8, c', x, V, A, f, hr, hsr, hHc_3, hHc_2, hc', isIntegralInProof_181, hHr_2, hxf, hxP⟩ :=
    factorialInProof_190 k d _ (factorialInProof_3 d) N 𝓛 c _ v ξ (by omega) hg2 hsize' ofPowerSeriesInProof hvImpl hξ hz
  have hMulEqMulLeMulOfNonnegRight : 2 * ((n : ℝ) + 2) * (factorialInProof_3 d : ℝ) ≤ ht x₀ := by
    have h4 : ((4 * (n + 2) * factorialInProof_3 d : ℕ) : ℝ) ≤ (factorialInProof_18 d n L : ℝ) := by exact_mod_cast hMC
    push_cast at h4
    have : 0 ≤ ((n : ℝ) + 2) * (factorialInProof_3 d : ℝ) := by positivity
    nlinarith
  have hle : ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) ≤ 𝓛.s * integralIdentityCoeffIdentity x₀ - factorialInProof_3 d :=
    NumberFieldFinrankCondition_24.subBound_2 hs hJ0Impl hContradiction hMulEqMulLeMulOfNonnegRight
  have hG' : FinitePlaceInfinitePlaceCondition x V (ht x₀ / ((2 * (n + 2) : ℕ) : ℝ)) := by
    refine hGLeMul k (Fin 𝓛.s) _ _ f x V _ _ hle ?_
    have e1 : x ∘ f = fun i : {i // aeval (lmulCharpoly k d x₀) (ξ i) ≠ 0} =>
        aeval (lmulCharpoly k d x₀) (ξ i) :=
      funext fun i => (hxf i).1
    have e2 : V.submatrix id f = Matrix.of fun b (i : {i // aeval (lmulCharpoly k d x₀) (ξ i) ≠ 0}) =>
        ∑ l, aeval (lmulCharpoly k d x₀) (pderiv l (ξ i)) * v b l := by
      ext b i
      simp [Matrix.submatrix_apply, (hxf i).2 b]
    rw [e1, e2]
    exact hG
  have htermImpl : ∀ l, ht (x l) ≤ (factorialInProof_3 d : ℝ) * (d : ℝ) ^ 2 * (ht x₀ + 1) + factorialInProof_3 d := by
    intro l
    obtain ⟨P, hP, hPx⟩ := hxP l
    rw [hPx]
    exact (hCLeH_2 k F d x₀ hd).2 _ P hP
  have hdd : d ≤ d ^ 2 := Nat.le_self_pow two_ne_zero d
  have hcard : Fintype.card (Fin 𝓛.s ⊕ Fin r) ≤ 2 * factorialInProof_3 d := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hsum := NumberFieldFinrankCondition_24.sumLePow_15 _ htermImpl hcard toAffineInProof_5 carrierInProof_16 hJ1
  have hC3 : 2 * factorialInProof_3 d ≤ factorialInProof_3 d ^ 3 := by
    have e : factorialInProof_3 d ^ 3 = factorialInProof_3 d * factorialInProof_3 d * factorialInProof_3 d := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.mul_le_mul toAffineInProof_5 toAffineInProof_5))
  have hrel := htraceInProof k (factorialInProof_3 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) Q 𝓛.s r renameInProof_8 c' x V A (ht x₀)
      (by omega)
    (NumberFieldFinrankCondition_24.mulLePow_11 d n L hL) hs hr (by omega) hHc_3
    (NumberFieldFinrankCondition_24.sizeBound_2 hHc_2 (NumberFieldFinrankCondition_24.maxLePow_6 d L)) isIntegralInProof_181
        (by rw [hc']; exact hJImpl) hsum hG'
  rw [hHr_2] at hrel
  exact hrel

end Arithmetic.RelativeForm

end
