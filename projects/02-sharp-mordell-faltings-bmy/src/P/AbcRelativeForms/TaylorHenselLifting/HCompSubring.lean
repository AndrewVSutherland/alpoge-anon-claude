module
public import P.AbcRelativeForms.TaylorHenselLifting.IsAdmissible

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement Arithmetic.V.EffectiveForm
    Arithmetic.V.EffectiveForm.ModelProximityRelations Arithmetic.V.WittTaylorExpansion
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

private theorem depMembership_8 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] (ω : ι → ℝ) : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
  classical
  rw [depIffSupport]
  intro a ha
  rw [show (1 : idealMvPowerSeries K dep) = monomial 0 1 from rfl] at ha
  have h0 : a = 0 := Finset.mem_singleton.1 (support_monomial_subset ha)
  rw [h0, asIdealEqP, map_zero]

private theorem depBound {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {x y : ℝ} {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω x) (h : x ≤ y) :
    Q ∈ submoduleDep p dep K ω y :=
  depIffSupport.2 fun b hb => (depIffSupport.1 hQ b hb).trans h

private theorem depMembership_6 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    [Nontrivial K] (v : elimInr dep) :
    (X v : idealMvPowerSeries K dep) ∈ submoduleDep p dep K 1 (natDegreeBound p v) := by
  classical
  rw [depIffSupport]
  intro a ha
  rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
  subst ha
  simp [asIdealEqP, Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem prodMemDep_3 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] {α : Type} (s : Finset α) (f : α → idealMvPowerSeries K dep) (g : α → ℝ) (e : α → ℕ)
    (hf : ∀ w ∈ s, f w ∈ submoduleDep p dep K 1 (g w)) :
    ∏ w ∈ s, f w ^ e w ∈ submoduleDep p dep K 1 (∑ w ∈ s, (e w : ℝ) * g w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_8 (p := p) (dep := dep) (K := K) 1
  | insert w s hw ih =>
    rw [Finset.prod_insert hw, Finset.sum_insert hw]
    exact mulMemDep (powMemDep (hf w (Finset.mem_insert_self _ _)) _)
      (ih fun w' hw' => hf w' (Finset.mem_insert_of_mem hw'))

private theorem bindMembership {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {naturalInProof_37 : κ → ℕ}
    {K : Type} [CommRing K] (φ : elimInr dep → idealMvPowerSeries K naturalInProof_37) (hφ : ∀ w, φ w ∈ submoduleDep p naturalInProof_37 K 1 (natDegreeBound p w))
    {γ : ℝ} {R : idealMvPowerSeries K dep} (hR : R ∈ submoduleDep p dep K 1 γ) : bind₁ φ R ∈ submoduleDep p naturalInProof_37 K 1 γ := by
  classical
  rw [R.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [bind₁_monomial, ← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (depBound (prodMemDep_3 _ _ _ _ fun w _ => hφ w) ?_)
  refine le_of_eq_of_le ?_ (depIffSupport.1 hR a ha)
  simp [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

private theorem powerSeriesEqAeval {p : ℕ} {ι : Type} {dep : ι → ℕ} {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (z : Pt p ι S) (c : K) : ev K dep z (C c) = algebraMap K S c := by
  change aeval _ (C c) = _
  exact aeval_C _ _

private theorem powEqOne_12 {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  rw [← mul_div_assoc, div_eq_one_iff_eq (pow_ne_zero _ hp)]
  ring

private theorem sumLeD {Φ K : Type} [Fintype Φ] [CommRing K] {G : MvPolynomial Φ K}
    {d : ℕ} (hG : G.totalDegree ≤ d) {α : Φ →₀ ℕ} (hα : α ∈ G.support) : ∑ l, α l ≤ d := by
  have h := le_totalDegree hα
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h.trans hG

private def coordImpl {ι : Type} {n : ℕ} (i : ι) (j : ℕ) (h : j < n) : elimInr fun _ : ι => n := ⟨(i, j), h⟩

section PrimeCharPCondition_18
variable {p n : ℕ} [Fact p.Prime] (hn : 0 < n)

private theorem coordMemPow {ι K : Type} [CommRing K] [Nontrivial K] (i : ι) :
    (X (coordImpl i 0 hn) : idealMvPowerSeries K fun _ : ι => n) ∈
      submoduleDep p (fun _ : ι => n) K 1 ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) := by
  have e : natDegreeBound p (coordImpl i 0 hn) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n := by simp only [natDegreeBound, coordImpl]
  rw [← e]
  exact depMembership_6 _

omit [Fact p.Prime] in
private theorem coordEqCoeff {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (z : Pt p ι S) (i : ι) :
    ev K (fun _ : ι => n) z (X (coordImpl i 0 hn)) = (z i).coeff 0 := by
  rw [depEqCoeff]
  rfl

private def depthInProof_2 {κ : Type} [Fintype κ] {K : Type} [CommRing K] (G : MvPolynomial κ K) :
    idealMvPowerSeries K fun _ : κ => n :=
  ∑ α ∈ G.support, C (G.coeff α) * ∏ l, X (coordImpl l 0 hn) ^ α l

omit [Fact p.Prime] in
private theorem subfieldEqDerivation {κ : Type} [Fintype κ] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (G : MvPolynomial κ K) (z : Pt p κ S) :
    ev K _ z (depthInProof_2 hn G) = aeval (fun l => (z l).coeff 0) G := by
  rw [aeval_def, eval₂_eq']
  simp only [depthInProof_2, map_sum, map_mul, map_prod, map_pow, powerSeriesEqAeval, coordEqCoeff]

private theorem depthMembership {κ : Type} [Fintype κ] {K : Type} [CommRing K] [Nontrivial K]
    (G : MvPolynomial κ K) (d : ℕ) (hG : G.totalDegree ≤ d) :
    depthInProof_2 hn G ^ p ^ (n - 1) ∈ submoduleDep p (fun _ : κ => n) K 1 d := by
  have h1 : depthInProof_2 hn G ∈
      submoduleDep p (fun _ : κ => n) K 1 (d * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    refine Submodule.sum_mem _ fun α hα => ?_
    rw [C_mul']
    refine Submodule.smul_mem _ _ (depBound (prodMemDep_3 Finset.univ
      (fun l => X (coordImpl l 0 hn)) (fun _ => (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) (fun l => α l)
      fun l _ => coordMemPow hn l) ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast sumLeD hG hα) (by positivity)
  refine depBound (powMemDep h1 (p ^ (n - 1))) (le_of_eq ?_)
  rw [mul_comm (d : ℝ), ← mul_assoc, powEqOne_12 hn, one_mul]

private def polynomialMvPolynomial_35 {Φ ζ : Type} [Fintype Φ] {K : Type} [CommRing K] (d : ℕ)
    (G : MvPolynomial Φ K) :
    idealMvPowerSeries K fun _ : ζ ⊕ Option Φ => n :=
  ∑ α ∈ G.support, C (G.coeff α) * (∏ l, X (coordImpl (.inr (some l)) 0 hn) ^ α l) *
    X (coordImpl (.inr none) 0 hn) ^ (d - ∑ l, α l)

omit [Fact p.Prime] in
private theorem supportAlgebraMap {Φ ζ : Type} [Fintype Φ] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (d : ℕ) (G : MvPolynomial Φ K) (z : Pt p (ζ ⊕ Option Φ) S) :
    ev K _ z (polynomialMvPolynomial_35 (ζ := ζ) hn d G) = ∑ α ∈ G.support, algebraMap K S (G.coeff α) *
      (∏ l, (z (.inr (some l))).coeff 0 ^ α l) * (z (.inr none)).coeff 0 ^ (d - ∑ l, α l) := by
  simp only [polynomialMvPolynomial_35, map_sum, map_mul, map_prod, map_pow, powerSeriesEqAeval, coordEqCoeff]

private theorem submoduleSumMem {Φ ζ : Type} [Fintype Φ] {K : Type} [CommRing K]
    [Nontrivial K] (d : ℕ) (G : MvPolynomial Φ K) (hG : G.totalDegree ≤ d) :
    polynomialMvPolynomial_35 (ζ := ζ) hn d G ^ p ^ (n - 1) ∈ submoduleDep p (fun _ : ζ ⊕ Option Φ => n) K 1 d := by
  have h1 : polynomialMvPolynomial_35 (ζ := ζ) hn d G ∈
      submoduleDep p (fun _ : ζ ⊕ Option Φ => n) K 1 (d * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    refine Submodule.sum_mem _ fun α hα => ?_
    have hs := sumLeD hG hα
    have hP := prodMemDep_3 (p := p) Finset.univ
      (fun l => (X (coordImpl (ι := ζ ⊕ Option Φ) (.inr (some l)) 0 hn) :
        idealMvPowerSeries K fun _ : ζ ⊕ Option Φ => n))
      (fun _ => (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) (fun l => α l)
      fun l _ => coordMemPow (p := p) hn _
    have hX := powMemDep (coordMemPow (p := p) (K := K) (ι := ζ ⊕ Option Φ) hn (.inr none))
      (d - ∑ l, α l)
    have hdimLe_2 := mulMemDep hP hX
    rw [mul_assoc, C_mul']
    refine Submodule.smul_mem _ _ (depBound hdimLe_2 (le_of_eq ?_))
    have e : ((d - ∑ l, α l : ℕ) : ℝ) = d - ∑ l, (α l : ℝ) := by
      rw [Nat.cast_sub hs]
      push_cast
      ring
    rw [e, ← Finset.sum_mul]
    ring
  refine depBound (powMemDep h1 (p ^ (n - 1))) (le_of_eq ?_)
  rw [mul_comm (d : ℝ), ← mul_assoc, powEqOne_12 hn, one_mul]

end PrimeCharPCondition_18

private theorem supportEqAeval {Φ K S : Type} [Fintype Φ] [CommRing K] [CommRing S] [Algebra K S]
    (G : MvPolynomial Φ K) (d : ℕ) (hG : G.totalDegree ≤ d) (x : Φ → S) (a t : S)
    (hat : a * t = 1) :
    a ^ d * ∑ α ∈ G.support,
      algebraMap K S (G.coeff α) * (∏ l, (x l * t) ^ α l) * t ^ (d - ∑ l, α l) = aeval x G := by
  rw [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hs := sumLeD hG hα
  have ht : t ^ (∑ l, α l) * t ^ (d - ∑ l, α l) = t ^ d := by rw [← pow_add, Nat.add_sub_cancel' hs]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  calc _ = algebraMap K S (G.coeff α) * (∏ l, x l ^ α l) *
        (t ^ (∑ l, α l) * t ^ (d - ∑ l, α l)) * a ^ d := by ring
    _ = _ := by rw [ht, mul_assoc _ (t ^ d), ← mul_pow, mul_comm t a, hat, one_pow, mul_one]

private def bindElimInr {ζ Φ : Type} {n : ℕ} (K : Type) [CommRing K] (R : idealMvPowerSeries K fun _ : ζ => n) :
    idealMvPowerSeries K fun _ : ζ ⊕ Option Φ => n :=
  bind₁ (fun w : elimInr (fun _ : ζ => n) => X (coordImpl (.inl w.1.1) w.1.2 w.2)) R

private theorem inlAeval_2 {ζ Φ : Type} {p n : ℕ} {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (z : Pt p (ζ ⊕ Option Φ) S) (R : idealMvPowerSeries K fun _ : ζ => n) :
    ev K _ z (bindElimInr (Φ := Φ) K R) = ev K _ (fun i => z (.inl i)) R := by
  change aeval _ (bind₁ _ R) = aeval _ R
  rw [aeval_bind₁]
  congr 2
  funext w
  exact aeval_X _ _

private theorem bindMembershipCoord {ζ Φ : Type} {p n : ℕ} [Fact p.Prime] {K : Type} [CommRing K]
    [Nontrivial K] {γ : ℝ} {R : idealMvPowerSeries K fun _ : ζ => n} (hR : R ∈ submoduleDep p _ K 1 γ) :
    bindElimInr (Φ := Φ) K R ∈ submoduleDep p (fun _ : ζ ⊕ Option Φ => n) K 1 γ := by
  refine bindMembership _ (fun w => ?_) hR
  have e : natDegreeBound p (coordImpl (ι := ζ ⊕ Option Φ) (n := n) (.inl w.1.1) w.1.2 w.2) = natDegreeBound p w := by
    simp only [natDegreeBound, coordImpl]
  rw [← e]
  exact depMembership_6 _

section diffInProof_2
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : WittVectorData Φ η ψ ζ)

private def emptyInProof_2 {R : Type} [CommRing R] (y : Φ ⊕ η ⊕ η → R) (e : η → ℤ) : R :=
  ∏ j, y (.inr (.inl j)) ^ (e j).toNat * y (.inr (.inr j)) ^ (-e j).toNat

private def inlEmpty {R : Type} [CommRing R] (y : Φ ⊕ η ⊕ η → R) (μ : Φ × (η → ℤ)) : R :=
  y (.inl μ.1) * emptyInProof_2 y μ.2

private def inlEmptyInl {R : Type} [CommRing R] (b D : ℕ) (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) : R :=
  inlEmpty y (𝒞.β f.1) ^ b * y (.inl f.2) ^ D

private def elimInlEmpty {R : Type} [CommRing R] (inv : Φ → Φ) (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) :
    ζ ⊕ Option Φ → R :=
  Sum.elim (fun i => (𝒞.z f.1 i).elim 0 (inlEmpty y)) fun o =>
    o.elim 1 (fun l => y (.inl l)) * y (.inl (inv f.2))

private theorem emptyIdentity_8 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Φ ⊕ η ⊕ η → R) (e : η → ℤ) : φ (emptyInProof_2 y e) = emptyInProof_2 (fun l => φ (y l)) e := by
  simp only [emptyInProof_2, map_prod, map_mul, map_pow]

private theorem inlEmptyIdentity {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Φ ⊕ η ⊕ η → R) (μ : Φ × (η → ℤ)) : φ (inlEmpty y μ) = inlEmpty (fun l => φ (y l)) μ := by
  simp only [inlEmpty, map_mul, emptyIdentity_8]

private theorem mapMulMapPowGt {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) :
    φ (inlEmptyInl 𝒞 b D y f) = inlEmptyInl 𝒞 b D (fun l => φ (y l)) f := by
  simp only [inlEmptyInl, map_mul, map_pow, inlEmptyIdentity]

private theorem arithmeticGt_9 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
    (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    φ (elimInlEmpty 𝒞 inv y f i) = elimInlEmpty 𝒞 inv (fun l => φ (y l)) f i := by
  rcases i with i | (_ | l)
  · cases h : 𝒞.z f.1 i <;> simp [elimInlEmpty, h, inlEmptyIdentity]
  · simp [elimInlEmpty]
  · simp [elimInlEmpty]

private theorem emptyEqProd {W : Type} [CommRing W] (v : Φ → W) (u : η → Wˣ) (e : η → ℤ) :
    emptyInProof_2 (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) e =
      ((∏ j, u j ^ e j : Wˣ) : W) := by
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Sum.elim_inr, Sum.elim_inl]
  conv_rhs => rw [← Int.toNat_sub_toNat_neg (e j)]
  rw [zpow_sub, zpow_natCast, zpow_natCast, ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]

private theorem elimEqMvPolynomial {W : Type} [CommRing W] (b D : ℕ) (v : Φ → W) (u : η → Wˣ)
    (f : ψ × Φ) :
    inlEmptyInl 𝒞 b D (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) f =
      𝒞.mvPolynomialInProof_81 b D v u f := by
  simp only [inlEmptyInl, inlEmpty, emptyEqProd, Sum.elim_inl, WittVectorData.mvPolynomialInProof_81, WittVectorData.mvPolynomialInProof_4,
    wittVector_13]

private theorem elimIdentity_38 {W : Type} [CommRing W] (inv : Φ → Φ) (v : Φ → W) (u : η → Wˣ)
    (f : ψ × Φ) :
    elimInlEmpty 𝒞 inv (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) f =
      𝒞.elimEvalIdentity inv v u f := by
  have hm : inlEmpty (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) =
      wittVector_13 v u :=
    funext fun μ => by simp only [inlEmpty, emptyEqProd, Sum.elim_inl, wittVector_13]
  funext i
  rcases i with i | o
  · simp only [elimInlEmpty, WittVectorData.elimEvalIdentity, WittVectorData.evalIdentity_2, Sum.elim_inl, hm]
  · simp only [elimInlEmpty, WittVectorData.elimEvalIdentity, Sum.elim_inr, Sum.elim_inl]

end diffInProof_2

private theorem wittVectorGt {γ A B : Type} [CommRing A] [CommRing B]
    {I : Ideal (MvPolynomial γ ℤ)} (φ : A →+* B) {c : γ → A} (hc : AevalCondition_2 I c) :
    AevalCondition_2 I fun g => φ (c g) := by
  intro g hg
  have e := comp_aeval_apply (f := c) φ.toIntAlgHom g
  rw [hc g hg, map_zero] at e
  exact e.symm

private theorem coeffEqOne_7 {γ Φ : Type} {s : ℕ} {𝓜 : ModelInProof γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalConditionIsUnitCondition 𝓜 I) {p : ℕ} [Fact p.Prime]
    {c : γ → WittVector p (PrimeFieldClosure p)} (hc : AevalCondition_2 I c) {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]
    {T : Pt p (Fin s) S} {Θ : WittVector p S} {v : Pt p Φ S} (h : IsPointWittVectorCondition 𝓜 p c T Θ v) (l : Φ) :
    (v l).coeff 0 * (v (𝓜.inv l)).coeff 0 = 1 := by
  have e := (hM (WittVector p S) _ T Θ v
    (wittVectorGt (WittVector.map (algebraMap (PrimeFieldClosure p) S)) hc) h.1 h.2.1 h.2.2).2.1 l
  rw [← WittVector.mul_coeff_zero, e, WittVector.one_coeff_zero]

private theorem coeffIdentity_106 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (x y : WittVector p S) (b D : ℕ) : (x ^ b * y ^ D).coeff 0 = x.coeff 0 ^ b * y.coeff 0 ^ D := by
  simp only [← WittVector.constantCoeff_apply, map_mul, map_pow]

private theorem coeffIdentity_84 {p n : ℕ} [Fact p.Prime] (hn : 0 < n) {S : Type}
    [CommRing S] {x y : WittVector p S} (h : WittVector.truncate n x = WittVector.truncate n y) :
    x.coeff 0 = y.coeff 0 := by
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨0, hn⟩ t) h
  simpa [WittVector.coeff_truncate] using this

theorem hCompSubring : WittVectorCondition_5 := by
  intro hComp hGNotMemIdeal γ Φ η ψ ζ _ _ _ s 𝓜 I 𝒞 n g k b hV hn p _ c hc hBallMembership_3
  classical
  obtain ⟨m, hSubringHComp, hF, hA, subringInProof_7, carrierInProof_19, vr, Γ, hrep, hcov⟩ := hComp γ Φ s 𝓜 I n g hV hn p c hc
  have hM : AevalConditionIsUnitCondition 𝓜 I := hV.1
  have hq0Impl : p ^ (n - 1) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  unfold InjectiveAlgeCondition at hBallMembership_3
  choose Q hQ using fun i => hBallMembership_3 (hSubringHComp i) (subringInProof_7 i) (carrierInProof_19 i) (vr i) (hrep i).1 (hrep i).2.1
  choose R hR using fun i f => (hQ i).2.2 f
  let P : MatrixCoeffCarrier (PrimeFieldClosure p) n Φ := ∑ j, depthInProof_2 hn (Γ j) ^ p ^ (n - 1) * Q j ^ b
  let subalgebraEnd_3 : ψ × Φ → idealMvPowerSeries (PrimeFieldClosure p) fun _ : ζ ⊕ Option Φ => n := fun f =>
    ∑ j, polynomialMvPolynomial_35 (ζ := ζ) hn (2 * g) (Γ j) ^ p ^ (n - 1) *
      bindElimInr (Φ := Φ) (PrimeFieldClosure p) (R j f.1) ^ b
  have hPdeg : P ∈ submoduleDep p (fun _ : Φ => n) (PrimeFieldClosure p) 1 ((b * k + 2 * g : ℕ) : ℝ) :=
    Submodule.sum_mem _ fun j _ => depBound (mulMemDep
      (depthMembership hn (Γ j) (2 * g) (hrep j).2.2.1) (powMemDep (hQ j).1 b))
      (le_of_eq (by push_cast; ring))
  have hDegreeLeMul : ∀ f, subalgebraEnd_3 f ∈
      submoduleDep p (fun _ : ζ ⊕ Option Φ => n) (PrimeFieldClosure p) 1 ((b * k + 2 * g : ℕ) : ℝ) := fun f =>
    Submodule.sum_mem _ fun j _ => depBound (mulMemDep
      (submoduleSumMem hn (2 * g) (Γ j) (hrep j).2.2.1)
      (powMemDep (bindMembershipCoord (hR j f.1).1) b)) (le_of_eq (by push_cast; ring))
  have hPolynomialIdentity_11 : ∀ {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (v : Pt p Φ S), ev (PrimeFieldClosure p) _ v P =
      ∑ j, aeval (fun l => (v l).coeff 0) (Γ j) ^ p ^ (n - 1) * ev (PrimeFieldClosure p) _ v (Q j) ^ b := by
    intro S _ _ v
    simp only [P, map_sum, map_mul, map_pow, subfieldEqDerivation]
  have hSubfieldIdentity_13 : ∀ i, ev (PrimeFieldClosure p) _ (vr i) P =
      aeval (fun l => (vr i l).coeff 0) (Γ i) ^ p ^ (n - 1) * ev (PrimeFieldClosure p) _ (vr i) (Q i) ^ b := by
    intro i
    rw [hPolynomialIdentity_11, Finset.sum_eq_single i]
    · intro j _ hj
      have h0 : aeval (fun l => (vr i l).coeff 0) (Γ j) = 0 := by
        by_contra h
        exact hj (((hrep j).2.2.2 i).1 h)
      rw [h0, zero_pow hq0Impl, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hSubfieldDistinct : ∀ i, ev (PrimeFieldClosure p) _ (vr i) P ≠ 0 := fun i => by
    rw [hSubfieldIdentity_13]
    exact mul_ne_zero (pow_ne_zero _ (((hrep i).2.2.2 i).2 rfl)) (pow_ne_zero _ (hQ i).2.1)
  have htrImpl : ∀ (Ω' : Type) [Field Ω'] [Algebra (PrimeFieldClosure p) Ω'] (v' : Pt p Φ Ω') (i : Fin m)
      (χ : hSubringHComp i →ₐ[PrimeFieldClosure p] Ω'), (∀ f, ∀ j < n, χ ((vr i f).coeff j) = (v' f).coeff j) →
      ∀ l, WittVector.truncate n (WittVector.map (χ : hSubringHComp i →+* Ω') (vr i l)) =
        WittVector.truncate n (v' l) := by
    intro Ω' _ _ v' i χ hχ l
    refine TruncatedWittVector.ext fun j => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
    exact hχ l j j.2
  have hPNeBot : InjectiveCondition_3 𝓜 p n c P := by
    intro Ω' _ _ T' carrierInProof v' hW hinj
    obtain ⟨i, χ, hχ⟩ := hcov Ω' T' carrierInProof v' hW hinj
    have hz : ev (PrimeFieldClosure p) (fun _ : Φ => n) (Pt.map (χ : hSubringHComp i →+* Ω') (vr i)) = ev (PrimeFieldClosure p) _ v' :=
      evalIdentity_5 fun l => htrImpl Ω' v' i χ hχ l
    rw [← hz, ← subfieldIdentity]
    exact (map_ne_zero_iff χ (RingHom.injective (χ : hSubringHComp i →+* Ω'))).2 (hSubfieldDistinct i)
  let U := aevalIdentity p (fun _ : Φ ⊕ η ⊕ η => n) (PrimeFieldClosure p)
  let Diff : ψ × Φ → MatrixCoeffCarrier (PrimeFieldClosure p) n (Φ ⊕ η ⊕ η) := fun f =>
    ev (PrimeFieldClosure p) (fun _ : Φ => n) (fun l => U (.inl l)) P -
      (inlEmptyInl 𝒞 b (2 * g) U f).coeff 0 ^ p ^ (n - 1) * ev (PrimeFieldClosure p) _ (elimInlEmpty 𝒞 𝓜.inv U f) (subalgebraEnd_3 f)
  have dvdTrans_3 : ∀ f {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (x : Pt p (Φ ⊕ η ⊕ η) S),
      ev (PrimeFieldClosure p) _ x (Diff f) = ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) P -
        (inlEmptyInl 𝒞 b (2 * g) x f).coeff 0 ^ p ^ (n - 1) *
          ev (PrimeFieldClosure p) _ (elimInlEmpty 𝒞 𝓜.inv x f) (subalgebraEnd_3 f) := by
    intro f S _ _ x
    set φ := ev (PrimeFieldClosure p) (fun _ : Φ ⊕ η ⊕ η => n) x with hφ
    have hU : ∀ l, WittVector.truncate n
        (WittVector.map (φ : MatrixCoeffCarrier (PrimeFieldClosure p) n (Φ ⊕ η ⊕ η) →+* S) (U l)) = WittVector.truncate n (x l) :=
      fun l => wittVectorIdentity_2 (dep := fun _ : Φ ⊕ η ⊕ η => n) (K := PrimeFieldClosure p) x l
    have h1 : φ (ev (PrimeFieldClosure p) (fun _ : Φ => n) (fun l => U (.inl l)) P) =
        ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) P := by
      rw [subfieldIdentity]
      exact DFunLike.congr_fun (evalIdentity_5 fun l => hU (.inl l)) P
    have h2 : φ ((inlEmptyInl 𝒞 b (2 * g) U f).coeff 0) = (inlEmptyInl 𝒞 b (2 * g) x f).coeff 0 := by
      have e1 := WittVector.map_coeff (φ : MatrixCoeffCarrier (PrimeFieldClosure p) n (Φ ⊕ η ⊕ η) →+* S)
        (inlEmptyInl 𝒞 b (2 * g) U f) 0
      rw [RingHom.coe_coe] at e1
      rw [← e1, mapMulMapPowGt]
      refine coeffIdentity_84 hn ?_
      rw [mapMulMapPowGt 𝒞 (WittVector.truncate n), mapMulMapPowGt 𝒞 (WittVector.truncate n)]
      simp only [hU]
    have h3 : φ (ev (PrimeFieldClosure p) _ (elimInlEmpty 𝒞 𝓜.inv U f) (subalgebraEnd_3 f)) =
        ev (PrimeFieldClosure p) _ (elimInlEmpty 𝒞 𝓜.inv x f) (subalgebraEnd_3 f) := by
      rw [subfieldIdentity]
      refine DFunLike.congr_fun (evalIdentity_5 fun i => ?_) (subalgebraEnd_3 f)
      change WittVector.truncate n (WittVector.map _ (elimInlEmpty 𝒞 𝓜.inv U f i)) = _
      rw [arithmeticGt_9, arithmeticGt_9 𝒞 (WittVector.truncate n),
        arithmeticGt_9 𝒞 (WittVector.truncate n)]
      simp only [hU]
    simp only [Diff, map_sub, map_mul, map_pow, h1, h2, h3]
  refine ⟨P, hPdeg, hPNeBot, fun f => ⟨subalgebraEnd_3 f, hDegreeLeMul f, ?_⟩⟩
  intro S _ _ T Θ v u hW
  have hgen : ∀ (Ω' : Type) [Field Ω'] [Algebra (PrimeFieldClosure p) Ω'] T' carrierInProof (v' : Pt p Φ Ω')
      (u' : η → (WittVector p Ω')ˣ), IsPointWittVectorCondition 𝓜 p c T' carrierInProof v' →
      Function.Injective (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T') → ev (PrimeFieldClosure p) _ (Sum.elim v'
        (Sum.elim (fun j => u' j) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) (Diff f) = 0 := by
    intro Ω' _ _ T' carrierInProof v' u' hW' hinj
    obtain ⟨i, χ, hχ⟩ := hcov Ω' T' carrierInProof v' hW' hinj
    let _ : Algebra (hSubringHComp i) Ω' := (χ : hSubringHComp i →+* Ω').toAlgebra
    have : IsScalarTower (PrimeFieldClosure p) (hSubringHComp i) Ω' :=
      IsScalarTower.of_algebraMap_eq fun a => (χ.commutes a).symm
    have hx : ev (PrimeFieldClosure p) (fun _ : Φ ⊕ η ⊕ η => n) (Sum.elim v'
        (Sum.elim (fun j => (u' j : WittVector p Ω')) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) =
        ev (PrimeFieldClosure p) _ (Sum.elim (Pt.map (algebraMap (hSubringHComp i) Ω') (vr i)) (Sum.elim
          (fun j => (u' j : WittVector p Ω')) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) := by
      refine evalIdentity_5 fun l => ?_
      rcases l with l | l
      · exact (htrImpl Ω' v' i χ hχ l).symm
      · rfl
    rw [hx, dvdTrans_3, sub_eq_zero, elimEqMvPolynomial, elimIdentity_38]
    simp only [Sum.elim_inl]
    have hAlgebraMapIdentity_98 : ∀ l, (Pt.map (algebraMap (hSubringHComp i) Ω') (vr i) l).coeff 0 =
        algebraMap (hSubringHComp i) Ω' ((vr i l).coeff 0) := fun l => WittVector.map_coeff _ _ _
    have hinv : (Pt.map (algebraMap (hSubringHComp i) Ω') (vr i) f.2).coeff 0 *
        (Pt.map (algebraMap (hSubringHComp i) Ω') (vr i) (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [hAlgebraMapIdentity_98, hAlgebraMapIdentity_98, ← map_mul, coeffEqOne_7 hM hc (hrep i).1, map_one]
    have hΓ : ∀ j, aeval (fun l => (Pt.map (algebraMap (hSubringHComp i) Ω') (vr i) l).coeff 0) (Γ j) =
        algebraMap (hSubringHComp i) Ω' (aeval (fun l => (vr i l).coeff 0) (Γ j)) := fun j => by
      simp only [hAlgebraMapIdentity_98]
      exact aeval_algebraMap_apply Ω' (fun l => (vr i l).coeff 0) (Γ j)
    rw [hPolynomialIdentity_11, WittVectorData.mvPolynomialInProof_81, coeffIdentity_106]
    simp only [subalgebraEnd_3, map_sum, map_mul, map_pow, supportAlgebraMap, inlAeval_2, Finset.mul_sum,
      WittVectorData.elimEvalIdentity, Sum.elim_inr, Sum.elim_inl, Option.elim, WittVector.mul_coeff_zero, one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ∀ (a y H R : Ω'), (a ^ b * y ^ (2 * g)) ^ p ^ (n - 1) * (H ^ p ^ (n - 1) * R ^ b) =
        (y ^ (2 * g) * H) ^ p ^ (n - 1) * (a ^ p ^ (n - 1) * R) ^ b from fun a y H R => by ring,
      supportEqAeval (Γ j) (2 * g) (hrep j).2.2.1 _ _ _ hinv]
    by_cases hj : j = i
    · subst hj
      have e : ev (PrimeFieldClosure p) _ (Pt.map (algebraMap (hSubringHComp j) Ω') (vr j)) (Q j) =
          algebraMap (hSubringHComp j) Ω' (ev (PrimeFieldClosure p) _ (vr j) (Q j)) :=
        (subfieldIdentity (IsScalarTower.toAlgHom (PrimeFieldClosure p) (hSubringHComp j) Ω') (vr j) (Q j)).symm
      rw [e, (hR j f.1).2 Ω' u', mvPolynomialIteratedPreimage]
    · have h0 : aeval (fun l => (vr i l).coeff 0) (Γ j) = 0 := by
        by_contra h
        exact hj (((hrep j).2.2.2 i).1 h)
      rw [hΓ j, h0, map_zero, zero_pow hq0Impl, zero_mul, zero_mul]
  have hz := hGNotMemIdeal γ Φ η s 𝓜 I hM p n c (Diff f) hc hn hgen S T Θ v u hW
  rw [dvdTrans_3, sub_eq_zero, elimEqMvPolynomial, elimIdentity_38] at hz
  simp only [Sum.elim_inl] at hz
  rw [mvPolynomialIteratedPreimage]
  exact hz

end Arithmetic.V.GrowthSteps
