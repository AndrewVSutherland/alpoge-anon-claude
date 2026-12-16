module
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.CenterInvariant2

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.XNeZeroWeightTheory
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

omit [Fact p.Prime] [CharP K p] in
theorem mvPolynomialIdentity_32 {d : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : Pt p (Fin d) S)
    (Q : idealMvPowerSeries K (fun _ : Fin d => m + 1)) :
    WittVectorDegrees.ev K z (rename (fun v : elimInr (fun _ : Fin d => m + 1) => v.1) Q) = ev K _ z Q :=
  aeval_rename _ _ _

theorem elimInrIffLab {d : ℕ} {P : MvPolynomial (WittVectorDegrees.V d) K}
    (hP : P ∈ supported K {v : WittVectorDegrees.V d | v.2 ≤ m}) :
    ∃ Q : idealMvPowerSeries K (fun _ : Fin d => m + 1),
      rename (fun v : elimInr (fun _ : Fin d => m + 1) => v.1) Q = P := by
  refine exists_rename_eq_of_vars_subset_range P _ Subtype.val_injective fun v hvImpl => ?_
  exact ⟨⟨v, Nat.lt_succ_of_le (mem_supported.1 hP hvImpl)⟩, rfl⟩

variable {k : Type} [Field k] [Algebra K k] {β : Type}
  {B' : β → Matrix (Fin 2) (Fin 2) (WittVector p K)} {μ₁ μ₂ T : ℕ}

theorem polynomialDvdArithmeticAction_2 {P : MvPolynomial (WittVectorDegrees.V 2) K} (hP : WittVectorDegrees.elimInProof_2 B' m μ₁ μ₂ T P) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) {ε : Fin 2 → WittVector p k[X]}
    (hε : ∀ i j, Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e)) ∣
      WittVectorDegrees.ev K (WittVectorDegrees.arithmeticActionImpl (B' b) ![u ^ e * u', l] + ε) P := by
  rcases lt_or_ge (μ₁ * e) (μ₂ + 2 * T * e) with hM | hM
  · simp [Nat.sub_eq_zero_of_le hM.le]
  obtain ⟨Φ, hΦ, hF0, hU, hdivImpl⟩ := WittVectorDegrees.algebraMapMemPolynomial (0 : k)
  simp only [map_zero, sub_zero] at hΦ hdivImpl
  refine hdivImpl _ _ ?_
  haveI := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k)
  change φ (WittVectorDegrees.ev K _ P) ∈ _
  rw [WittVectorDegrees.subfieldIdentity]
  set W := WittVector.map (p := p) (φ : k[X] →+* RatFunc k) with hW
  have hk (c : K) : algebraMap K (RatFunc k) c ∈ Φ.F 0 :=
    IsScalarTower.algebraMap_apply K k[X] (RatFunc k) c ▸ hF0 _
  have dependsOnInProof_14 (a) : WittVectorDegrees.AnalyticAtCondition Φ 0 m (W a) := fun j _ => by rw [zero_mul]; exact hF0 (a.coeff j)
  have hIccEqNNReal (i j) : (W (ε i)).coeff j ∈ Φ.F (-((e + m + 1 : ℕ) : ℤ) * (p : ℤ) ^ j) := by
    obtain ⟨c, hc⟩ := hε i j
    have h := Φ.mul (Φ.pow hΦ.mem ((e + m + 1) * p ^ j)) (hF0 c)
    rw [← map_pow (algebraMap k[X] (RatFunc k)), ← map_mul, ← hc] at h
    rw [show -((e + m + 1 : ℕ) : ℤ) * (p : ℤ) ^ j = ((e + m + 1) * p ^ j : ℕ) * -1 + 0 by
      push_cast; ring]
    exact h
  have hptImpl : (fun i => W ((WittVectorDegrees.arithmeticActionImpl (B' b) ![u ^ e * u', l] + ε) i)) = WittVectorDegrees.arithmeticActionImpl (B' b)
      (fun i => W u ^ ![e, 0] i * ![W u', W l] i + WittVectorDegrees.arithmeticActionImpl B (fun i => W (ε i)) i) := by
    rw [WittVectorDegrees.arithmeticActionIdentity_5, WittVectorDegrees.arithmeticActionIdentity_4, hB, WittVectorDegrees.arithmeticActionEqEval]
    funext i
    rw [Pi.add_apply, map_add, hW, WittVectorDegrees.wittVectorEqArithmeticAction]
    congr 2
    funext i
    fin_cases i <;> simp
  have hsum : ∑ i, ![e, 0] i = e := by simp [Fin.sum_univ_two]
  have key := WittVectorDegrees.MemSupportedPoleTheory.centerInvariant (Z := W u) (S := ![W u', W l]) (η := WittVectorDegrees.arithmeticActionImpl B fun i => W (ε i))
    (e := ![e, 0]) (i0 := 0) (E := e + m + 1) hΦ hk hP b he (fun i => by fin_cases i <;> simp)
    (dependsOnInProof_14 u) (show algebraMap k[X] (RatFunc k) (u.coeff 0) = _ by rw [hu])
    (fun i => by fin_cases i <;> exact dependsOnInProof_14 _) (fun i => by fin_cases i; exacts [hU _ hu', hU _ hl])
    (fun i => WittVectorDegrees.AnalyticAtCondition.arithmeticActionImpl hk B (fun i j _ => hIccEqNNReal i j) i) (by rwa [hsum])
  rw [hsum, ← hptImpl] at key
  exact key

def wt (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : ProjectiveVarietiesCondition dep) : ℕ :=
  Finsupp.weight (fun v : elimInr dep => p ^ v.1.2) I

theorem polynomialDvdArithmeticAction [Infinite k] {Q : idealMvPowerSeries K (fun _ : Fin 2 => m + 1)}
    (hP : WittVectorDegrees.elimInProof_2 B' m μ₁ μ₂ T (rename (fun v : elimInr (fun _ : Fin 2 => m + 1) => v.1) Q)) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) (I : ProjectiveVarietiesCondition (fun _ : Fin 2 => m + 1)) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I) ∣
      ev K _ (WittVectorDegrees.arithmeticActionImpl (B' b) ![u ^ e * u', l]) (D p K I Q) := by
  let w : elimInr (fun _ : Fin 2 => m + 1) → ℕ := fun v => (e + m + 1) * p ^ v.1.2
  have hwt : Finsupp.weight w I = (e + m + 1) * wt p I := by
    simp only [w, wt, Finsupp.weight_apply, Finsupp.mul_sum, smul_eq_mul]
    exact Finsupp.sum_congr fun v _ => by ring
  have hG : ev K _ (WittVectorDegrees.arithmeticActionImpl (B' b) ![u ^ e * u', l]) (D p K I Q) = (MvPolynomial.map
      (ev K _ (WittVectorDegrees.arithmeticActionImpl (B' b) ![u ^ e * u', l])).toRingHom (isRelPrimeBind p _ K Q)).coeff I := by
    rw [coeff_map, pderivIdentity_2]
    rfl
  rw [← hwt, hG]
  refine WittVectorDegrees.finsuppDvdCoeff w Polynomial.X_ne_zero _ _ (fun ξ => ?_) I
  set ε : Pt p (Fin 2) k[X] := fun i => WittVector.mk p fun j => if h : j < m + 1 then
    Polynomial.X ^ ((e + m + 1) * p ^ j) * Polynomial.C (ξ ⟨(i, j), h⟩) else 0 with hε
  have hDerivativeIdentity_5 (i j) : Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j := by
    rw [hε, WittVector.coeff_mk]
    split_ifs <;> simp
  have htermImpl (J : ProjectiveVarietiesCondition (fun _ : Fin 2 => m + 1)) : ev K _ ε (monomial J 1) =
      ∏ v ∈ J.support, (Polynomial.X ^ w v * Polynomial.C (ξ v)) ^ J v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [hε, WittVector.coeff_mk, dif_pos v.2]
    all_goals rfl
  have hdvd := polynomialDvdArithmeticAction_2 hP b hB he hu hu' hl hDerivativeIdentity_5
  rw [mvPolynomialIdentity_32, aevalIdentity_10 _ ε Q (subset_refl _)] at hdvd
  rw [eval_map, eval₂_eq]
  convert hdvd using 2 with J _
  rw [htermImpl]
  all_goals rfl

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.XNeZeroWeightTheory
