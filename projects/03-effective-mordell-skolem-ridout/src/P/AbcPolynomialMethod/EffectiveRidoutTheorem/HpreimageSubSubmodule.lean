module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.SumEqCoeff
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.QMemSubmoduleDep

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section elementInProof
variable {p : ℕ} [Fact p.Prime] {ι : Type} {K : Type} [CommRing K]

private theorem aevalIdentityEqElimInr_5 {n : ℕ} (l : ι) {j : ℕ} (h : j < n) :
    (aevalIdentity p (fun _ : ι => n) K l).coeff j = X (⟨(l, j), h⟩ : elimInr fun _ : ι => n) := by
  simp only [aevalIdentity, WittVector.coeff_mk, dif_pos h]
  rfl

private theorem elimInrEqCoeff {S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : Pt p ι S) (l : ι) {j : ℕ} (h : j < n) :
    ev K (fun _ : ι => n) z (X (⟨(l, j), h⟩ : elimInr fun _ : ι => n)) = (z l).coeff j :=
  aeval_X _ _

private theorem depMembership_12 {dep : ι → ℕ} (v : elimInr dep) : (X v : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K 1 (natDegreeBound p v) := by
  refine depIffSupport_2.2 fun a ha => ?_
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), asIdealEqP, Finsupp.weight_single]
  simp

private theorem prodMemDep {dep : ι → ℕ} {β : Type} (s : Finset β) (f : β → idealMvPowerSeries K dep) (γ : β → ℝ)
    (h : ∀ i ∈ s, f i ∈ submoduleDep p dep K 1 (γ i)) : ∏ i ∈ s, f i ∈ submoduleDep p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine depIffSupport.2 fun a ha => ?_
    rw [mem_support_iff, coeff_one] at ha
    split_ifs at ha with h0
    · subst h0; simp [asIdealEqP]
    · exact absurd rfl ha
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulMemDep (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private theorem prodMemSubmoduleDep_5 {dep : ι → ℕ} {β : Type} (s : Finset β) (f : β → idealMvPowerSeries K dep) (γ : β → ℝ)
    (h : ∀ i ∈ s, f i ∈ submoduleDep_2 p dep K 1 (γ i)) : ∏ i ∈ s, f i ∈ submoduleDep_2 p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine depIffSupport_2.2 fun a ha => ?_
    rw [mem_support_iff, coeff_one] at ha
    split_ifs at ha with h0
    · subst h0; simp [asIdealEqP]
    · exact absurd rfl ha
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulMemDep_3 (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private theorem qMemDep {dep : ι → ℕ} {Q : idealMvPowerSeries K dep} {γ γ' : ℝ} (h : Q ∈ submoduleDep p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ submoduleDep p dep K 1 γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 h a ha).trans hγ

private def elimInr_83 (n : ℕ) (l : ι) : {v : elimInr (fun _ : ι => n) // v.1.1 = l} ≃ Fin n where
  toFun v := ⟨v.1.1.2, v.1.2⟩
  invFun j := ⟨⟨(l, j), j.2⟩, rfl⟩
  left_inv v := by
    obtain ⟨⟨⟨l', j⟩, hj⟩, hl⟩ := v
    dsimp only at hl
    subst hl
    rfl
  right_inv _ := rfl

private theorem prodEqElimInr [Fintype ι] [DecidableEq ι] {M : Type} [CommMonoid M] (n : ℕ) (l : ι)
    (f : elimInr (fun _ : ι => n) → M) :
    ∏ v, f v = (∏ j : Fin n, f ⟨(l, j), j.2⟩) * ∏ v : {v : elimInr (fun _ : ι => n) // ¬ v.1.1 = l}, f v.1 := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : elimInr (fun _ : ι => n) => v.1.1 = l) f]
  congr 1
  refine Fintype.prod_equiv (elimInr_83 n l) _ _ fun v => ?_
  obtain ⟨⟨⟨l', j⟩, hj⟩, hl⟩ := v
  dsimp only at hl
  subst hl
  rfl

private theorem sumEqElimInr [Fintype ι] [DecidableEq ι] (n : ℕ) (l : ι) (f : elimInr (fun _ : ι => n) → ℝ) :
    ∑ v, f v = (∑ j : Fin n, f ⟨(l, j), j.2⟩) + ∑ v : {v : elimInr (fun _ : ι => n) // ¬ v.1.1 = l}, f v.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v : elimInr (fun _ : ι => n) => v.1.1 = l) f]
  congr 1
  refine Fintype.sum_equiv (elimInr_83 n l) _ _ fun v => ?_
  obtain ⟨⟨⟨l', j⟩, hj⟩, hl⟩ := v
  dsimp only at hl
  subst hl
  rfl

private theorem sumIdentity_653 [Fintype ι] {dep : ι → ℕ} (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p ω a = ∑ v, (a v : ℝ) * (ω v.1.1 * natDegreeBound p v) := by
  rw [asIdealEqP, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [nsmul_eq_mul]

private theorem monomialEqProd [Fintype ι] {dep : ι → ℕ} (a : ProjectiveVarietiesCondition dep) :
    (monomial a (1 : K) : idealMvPowerSeries K dep) = ∏ v, X v ^ a v := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

private theorem monomialEqAevalIdentity [Fintype ι] [DecidableEq ι] (n : ℕ) (l : ι) (a : ProjectiveVarietiesCondition fun _ : ι => n) :
    (monomial a (1 : K) : idealMvPowerSeries K fun _ : ι => n) =
      (∏ j : Fin n, (aevalIdentity p (fun _ : ι => n) K l).coeff j ^ a ⟨(l, (j : ℕ)), j.2⟩) *
        ∏ v : {v : elimInr (fun _ : ι => n) // ¬ v.1.1 = l}, X v.1 ^ a v.1 := by
  rw [monomialEqProd, prodEqElimInr n l]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [aevalIdentityEqElimInr_5 l j.2]
  exact rfl

private theorem depInProof_127 {n : ℕ} (hn : 1 ≤ n) (l : ι) {j : ℕ} (h : j < n) :
    natDegreeBound p (dep := fun _ : ι => n) ⟨(l, j), h⟩ = (p : ℝ) ^ j / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [natDegreeBound]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, add_comm 1 m, pow_succ, pow_succ]
  field_simp

end elementInProof

private theorem powIdentity_1219 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    (p : ℝ) ^ (i + 1) / (p : ℝ) ^ n = (p : ℝ) ^ i / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, add_comm 1 m, pow_succ, pow_succ]
  field_simp

private theorem monomialMemSubmodule_2 (hW : PrimeDepCondition_28) {p : ℕ} [Fact p.Prime] {n k R : ℕ}
    (F : MvPolynomial (Fin 2) ℤ) (g : ℕ) (e : Fin R) (E : ℝ) (hn : 1 ≤ n) (naturalInProof_42 : ((e : ℕ) + 1 : ℝ) * E ≤ k)
    (a : ProjectiveVarietiesCondition fun _ : ArithmeticRothCarrier R => n) (haE : asIdealEqP p 1 a ≤ E) (hagImpl : (g : ℝ) + 1 ≤ asIdealEqP p (inlInProof_24 R) a) :
    (monomial a (1 : ResidueGeometry.PrimeFieldClosure p) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticRothCarrier R => n) ∈
      (Submodule.span (ResidueGeometry.PrimeFieldClosure p)
          {grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inr (e, 0)) : MvPolynomial (ArithmeticRothCarrier R) ℤ)) ^
            (((e : ℕ) - (n - 1)) * g)} ⊔
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (subfieldInProof_19 p n R F)) * submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 k := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs0 : (0 : ℝ) < (p : ℝ) ^ (n - 1) := pow_pos hp0 _
  set W := (aevalIdentity p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (Sum.inr (e, 0))) ^ (e : ℕ) *
    aevalIdentity p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (Sum.inr (e, 1)) with hWdef
  set ρ := aevalIdentity p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (Sum.inl 2) - W with hMaxSqrtEqMax
  have hrel : subfieldInProof_19 p n R F (Sum.inr e) = ρ := by
    rw [hMaxSqrtEqMax, hWdef]
    simp [subfieldInProof_19, mvPolynomialInProof_121]
  have hAevalIdentity_63 : W + ρ = aevalIdentity p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (Sum.inl 2) := by
    rw [hMaxSqrtEqMax]; ring
  set N : ℕ := ∑ j : Fin n, a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩ * p ^ (j : ℕ) with hXIdentity_2
  set inrGt : ℝ := ∑ v : {v : elimInr (fun _ : ArithmeticRothCarrier R => n) // ¬ v.1.1 = Sum.inl 2}, (a v.1 : ℝ) * natDegreeBound p v.1
    with depInProof_169
  have hNsImpl : ∑ j : Fin n, (a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩ : ℝ) * natDegreeBound p (dep := fun _ : ArithmeticRothCarrier R => n)
      ⟨(Sum.inl 2, (j : ℕ)), j.2⟩ = (N : ℝ) / (p : ℝ) ^ (n - 1) := by
    rw [hXIdentity_2]; push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [depInProof_127 hn]; ring
  have hdegImpl : asIdealEqP p 1 a = (N : ℝ) / (p : ℝ) ^ (n - 1) + inrGt := by
    rw [sumIdentity_653, sumEqElimInr n (Sum.inl 2), ← hNsImpl, depInProof_169]
    simp
  have hMinpolyIdentity_6 : asIdealEqP p (inlInProof_24 R) a = (N : ℝ) / (p : ℝ) ^ (n - 1) := by
    rw [sumIdentity_653, sumEqElimInr n (Sum.inl 2), ← hNsImpl]
    have h2 : ∑ v : {v : elimInr (fun _ : ArithmeticRothCarrier R => n) // ¬ v.1.1 = Sum.inl 2},
        (a v.1 : ℝ) * (inlInProof_24 R v.1.1.1 * natDegreeBound p v.1) = 0 :=
      Finset.sum_eq_zero fun v _ => by simp [inlInProof_24, v.2]
    rw [h2, add_zero]
    simp [inlInProof_24]
  have hdR : 0 ≤ inrGt := Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (valuePos_16 (p := p) v.1).le
  have hDE : (N : ℝ) / (p : ℝ) ^ (n - 1) + inrGt ≤ E := hdegImpl ▸ haE
  have hCoeffLeN : (g : ℝ) + 1 ≤ (N : ℝ) / (p : ℝ) ^ (n - 1) := hMinpolyIdentity_6 ▸ hagImpl
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have he0 : (0 : ℝ) ≤ (e : ℕ) := Nat.cast_nonneg _
  have hE0 : 0 ≤ E := by linarith
  have hAddLeLog : ((e : ℕ) + 1 : ℝ) * ((N : ℝ) / (p : ℝ) ^ (n - 1) + inrGt) ≤ k :=
    (mul_le_mul_of_nonneg_left hDE (by linarith)).trans naturalInProof_42
  have hPowIdentity_360 : E ≤ k := by nlinarith
  have hUnivGtGood_2 : (g + 1) * p ^ (n - 1) ≤ N := by
    have h1 := (le_div_iff₀ hs0).1 hCoeffLeN
    exact_mod_cast h1
  have hAlgebraMapEqMulMem : ∀ b' : Fin n → ℕ, ∏ i : Fin n, W.coeff i ^ b' i ∈ submoduleDep p (fun _ : ArithmeticRothCarrier R => n)
      (ResidueGeometry.PrimeFieldClosure p) 1 (((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, b' i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1))) := by
    intro b'
    refine qMemDep (prodMemDep Finset.univ _ (fun i : Fin n => (b' i : ℝ) *
      ((((e : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((i : ℕ) + 1) / (p : ℝ) ^ n))
      fun i _ => powMemDep (aevalIdentityMemSubmoduleDep_2 n _ _ _ i) (b' i)) (le_of_eq ?_)
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_div_assoc, powIdentity_1219 hn]
    ring
  have hCoeffMemSubmoduleDep : ∀ c' : Fin n → ℕ, ∏ i : Fin n, ρ.coeff i ^ c' i ∈ submoduleDep p (fun _ : ArithmeticRothCarrier R => n)
      (ResidueGeometry.PrimeFieldClosure p) 1 (((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, c' i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1))) := by
    intro c'
    refine qMemDep (prodMemDep Finset.univ _ (fun i : Fin n => (c' i : ℝ) *
      ((((e : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((i : ℕ) + 1) / (p : ℝ) ^ n))
      fun i _ => powMemDep (aevalIdentityMemSubmoduleDep n _ _ _ _ i) (c' i)) (le_of_eq ?_)
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_div_assoc, powIdentity_1219 hn]
    ring
  set submoduleInProof_30 := ∏ v : {v : elimInr (fun _ : ArithmeticRothCarrier R => n) // ¬ v.1.1 = Sum.inl 2},
    (X v.1 : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticRothCarrier R => n) ^ a v.1 with subfieldInProof_133
  have sqrtCard_3 : submoduleInProof_30 ∈ submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 inrGt :=
    prodMemDep _ _ _ fun v _ => powMemDep (depIffSupport.2 fun b hb => (depIffSupport_2.1 (depMembership_12 v.1) b hb).le) (a v.1)
  have hmono : (monomial a (1 : ResidueGeometry.PrimeFieldClosure p) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticRothCarrier R => n) =
      (∏ j : Fin n, (W + ρ).coeff j ^ a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩) * submoduleInProof_30 := by
    rw [hAevalIdentity_63, subfieldInProof_133]
    exact monomialEqAevalIdentity n (Sum.inl 2) a
  have hspanImpl := sumEqCoeff (K := ResidueGeometry.PrimeFieldClosure p) n W ρ
    (fun j : Fin n => a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩)
  have hv0Impl : 0 < n := by omega
  have hEqInProof_34 : grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p)
      (MvPolynomial.map (Int.castRingHom _) (X (Sum.inr (e, 0)) : MvPolynomial (ArithmeticRothCarrier R) ℤ)) =
      X (⟨(Sum.inr (e, 0), 0), hv0Impl⟩ : elimInr fun _ : ArithmeticRothCarrier R => n) ^ p ^ (n - 1) := by
    simp only [grpOver, map_X, aeval_X]
    rw [aevalIdentityEqElimInr_5 (Sum.inr (e, 0)) hv0Impl] <;> exact rfl
  rw [hEqInProof_34, hmono]
  revert hspanImpl
  generalize (∏ j : Fin n, (W + ρ).coeff j ^ a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩) = z
  intro hz
  induction hz using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
  | mem z hz =>
    obtain ⟨b, c, hbc, rfl⟩ := hz
    have hsum : (∑ i : Fin n, b i * p ^ (i : ℕ)) + ∑ i : Fin n, c i * p ^ (i : ℕ) = N := by
      rw [hXIdentity_2, ← hbc, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsplit : (∏ i : Fin n, W.coeff i ^ b i * ρ.coeff i ^ c i) * submoduleInProof_30 =
        (∏ i : Fin n, ρ.coeff i ^ c i) * ((∏ i : Fin n, W.coeff i ^ b i) * submoduleInProof_30) := by
      rw [Finset.prod_mul_distrib]; ring
    have hCoeffMembership_2 : (∏ i : Fin n, W.coeff i ^ b i * ρ.coeff i ^ c i) * submoduleInProof_30 ∈
        submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 k := by
      rw [hsplit]
      refine qMemDep (mulMemDep (hCoeffMemSubmoduleDep c) (mulMemDep (hAlgebraMapEqMulMem b) sqrtCard_3)) ?_
      refine le_trans ?_ hAddLeLog
      have hN' : ((∑ i : Fin n, b i * p ^ (i : ℕ) : ℕ) : ℝ) + ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) = N := by
        exact_mod_cast hsum
      have key : ((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1)) +
          (((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, b i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1)) + inrGt) =
          ((e : ℕ) + 1 : ℝ) * ((N : ℝ) / (p : ℝ) ^ (n - 1)) + inrGt := by
        rw [← hN', add_div]; ring
      have h3 : inrGt ≤ ((e : ℕ) + 1 : ℝ) * inrGt := by nlinarith
      rw [key]; nlinarith
    by_cases hc : p ^ (n - 1) ≤ ∑ i : Fin n, c i * p ^ (i : ℕ)
    ·
      rw [hsplit]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_right ?_) ?_
      · set finsuppEquivFunOnFinite_3 := ∏ i : Fin n, (X (⟨(Sum.inr e, (i : ℕ)), i.2⟩ : elimInr fun _ : ArithmeticRothCarrier_2 R => n) :
          idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticRothCarrier_2 R => n) ^ c i with subfieldInProof_134
        have logHeightLeFinrank : ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticRothCarrier_2 R => n) (subfieldInProof_19 p n R F) finsuppEquivFunOnFinite_3 =
            ∏ i : Fin n, ρ.coeff i ^ c i := by
          rw [subfieldInProof_134, map_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [map_pow, elimInrEqCoeff, hrel]
        have hrm := prodMemSubmoduleDep_5 (p := p) Finset.univ (fun i : Fin n => (X (⟨(Sum.inr e, (i : ℕ)), i.2⟩ :
          elimInr fun _ : ArithmeticRothCarrier_2 R => n) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticRothCarrier_2 R => n) ^ c i)
          (fun i => (c i : ℝ) * natDegreeBound p (dep := fun _ : ArithmeticRothCarrier_2 R => n) ⟨(Sum.inr e, (i : ℕ)), i.2⟩)
          fun i _ => powMemDep_2 (depMembership_12 _) (c i)
        have hγ : ∑ i : Fin n, (c i : ℝ) * natDegreeBound p (dep := fun _ : ArithmeticRothCarrier_2 R => n) ⟨(Sum.inr e, (i : ℕ)), i.2⟩ =
            ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) := by
          push_cast
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [depInProof_127 hn]; ring
        have hc' : (p : ℝ) ^ (n - 1) ≤ ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast hc
        have cardInProof_126 : ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) ≤ N := by exact_mod_cast (hsum ▸ Nat.le_add_left _ _)
        have hgeImpl : 1 ≤ ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) := (one_le_div hs0).2 hc'
        have hle : ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ k := by
          have := div_le_div_of_nonneg_right cardInProof_126 hs0.le
          linarith
        rw [← logHeightLeFinrank]
        refine Submodule.mem_map_of_mem (f := (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticRothCarrier_2 R => n)
          (subfieldInProof_19 p n R F)).toLinearMap) (Submodule.mem_inf.2 ⟨?_, ?_⟩)
        · exact depIffSupport_3.2 fun x hx => by rw [depIffSupport_2.1 hrm x hx, hγ]; exact hgeImpl
        · exact depIffSupport.2 fun x hx => by rw [depIffSupport_2.1 hrm x hx, hγ]; exact hle
      · refine qMemDep (mulMemDep (hAlgebraMapEqMulMem b) sqrtCard_3) ?_
        refine le_trans ?_ hAddLeLog
        have isIntegralAdjoin_72 : ((∑ i : Fin n, b i * p ^ (i : ℕ) : ℕ) : ℝ) ≤ N := by exact_mod_cast (hsum ▸ Nat.le_add_right _ _)
        have h4 := div_le_div_of_nonneg_right isIntegralAdjoin_72 hs0.le
        have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ (e : ℕ) + 1 by linarith)
        have h3 : inrGt ≤ ((e : ℕ) + 1 : ℝ) * inrGt := by nlinarith
        nlinarith
    ·
      push_neg at hc
      have hwb : g * p ^ (n - 1) ≤ ∑ i : Fin n, b i * p ^ (i : ℕ) := by nlinarith
      set v0 : elimInr (fun _ : ArithmeticRothCarrier R => n) := ⟨(Sum.inr (e, 0), 0), hv0Impl⟩ with elimInrInr
      have hdvd : (X v0 : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticRothCarrier R => n) ^ (p ^ (n - 1) * (((e : ℕ) - (n - 1)) * g)) ∣
          ∏ i : Fin n, W.coeff i ^ b i := by
        by_cases hμ : (e : ℕ) ≤ n - 1
        · rw [Nat.sub_eq_zero_of_le hμ, zero_mul, mul_zero, pow_zero]
          exact one_dvd _
        · push_neg at hμ
          have hdi : ∀ i : Fin n, (X v0 : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticRothCarrier R => n) ^
              (((e : ℕ) - (n - 1)) * p ^ (i : ℕ)) ∣ W.coeff i := fun i => by
            have h1 := hW p (ArithmeticRothCarrier R) (fun _ => n) (Sum.inr (e, 0)) (Sum.inr (e, 1)) e i i.2 (by omega)
            rw [Ideal.mem_span_singleton] at h1
            exact dvd_trans (pow_dvd_pow _ (Nat.mul_le_mul_right _ (by omega))) h1
          have h2 := Finset.prod_dvd_prod_of_dvd (s := Finset.univ)
            (fun i : Fin n => (X v0 : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticRothCarrier R => n) ^
              (((e : ℕ) - (n - 1)) * p ^ (i : ℕ) * b i))
            (fun i : Fin n => W.coeff i ^ b i) fun i _ => by rw [pow_mul]; exact pow_dvd_pow_of_dvd (hdi i) _
          rw [Finset.prod_pow_eq_pow_sum] at h2
          refine dvd_trans (pow_dvd_pow _ ?_) h2
          rw [show ∑ i : Fin n, ((e : ℕ) - (n - 1)) * p ^ (i : ℕ) * b i =
              ((e : ℕ) - (n - 1)) * ∑ i : Fin n, b i * p ^ (i : ℕ) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
          calc p ^ (n - 1) * (((e : ℕ) - (n - 1)) * g) = ((e : ℕ) - (n - 1)) * (g * p ^ (n - 1)) := by ring
            _ ≤ ((e : ℕ) - (n - 1)) * ∑ i : Fin n, b i * p ^ (i : ℕ) := Nat.mul_le_mul_left _ hwb
      obtain ⟨t, ht⟩ := hdvd
      have hfac : (∏ i : Fin n, W.coeff i ^ b i * ρ.coeff i ^ c i) * submoduleInProof_30 =
          (X v0 ^ p ^ (n - 1)) ^ (((e : ℕ) - (n - 1)) * g) * (t * (∏ i : Fin n, ρ.coeff i ^ c i) * submoduleInProof_30) := by
        rw [hsplit, ht, ← pow_mul]; ring
      rw [hfac]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
      refine qMemSubmoduleDep_16 (a := Finsupp.single v0 (p ^ (n - 1) * (((e : ℕ) - (n - 1)) * g)))
        (fun _ => zero_le_one) ?_
      rw [← X_pow_eq_monomial, pow_mul, ← hfac]
      exact hCoeffMembership_2

theorem hpreimageSubSubmodule (hW : PrimeDepCondition_28) : PrimeMvPolynomialCondition_28 := by
  intro p _ n k R F g e E P hn naturalInProof_42 hP
  classical
  obtain ⟨hpreimageSub, boundedDegree_141⟩ := Submodule.mem_inf.1 hP
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : ResidueGeometry.PrimeFieldClosure p) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm]
  exact Submodule.smul_mem _ _
    (monomialMemSubmodule_2 hW F g e E hn naturalInProof_42 a (depIffSupport.1 hpreimageSub a ha) (depIffSupport_3.1 boundedDegree_141 a ha))

end Arithmetic.Roth
