module

public import P.EffectiveFunctionFields.BirationalPresentations.LiftCondition4

public section
namespace Arithmetic.CurveReduction.EffectiveFormImpl
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier pull BallEtaleSizedIteratesData InjectiveSubmoduleDepCondition)

section degrees
variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K] {dep : L → ℕ} {ω : L → ℝ}

private theorem depBound {g g' : ℝ} (h : g ≤ g') : submoduleDep p dep K ω g ≤ submoduleDep p dep K ω g' :=
  fun _ hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

private theorem depMembership_2 {g : ℝ} (hg : 0 ≤ g) : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω g := by
  have h := powMemDep (p := p) (ω := ω) (Submodule.zero_mem (submoduleDep p dep K ω 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  exact depBound hg h

private theorem xMemSubmoduleDep_4 {H : Submodule K (idealMvPowerSeries K dep)} {g : ℝ} (hg : 0 ≤ g) {x : idealMvPowerSeries K dep}
    (hx : x ∈ H) : x ∈ H * submoduleDep p dep K ω g := by
  simpa using Submodule.mul_mem_mul hx (depMembership_2 (p := p) (ω := ω) hg)

private theorem submoduleDepBound_2 {H : Submodule K (idealMvPowerSeries K dep)} {g g' : ℝ} (h : g ≤ g') :
    H * submoduleDep p dep K ω g ≤ H * submoduleDep p dep K ω g' :=
  mul_le_mul' le_rfl (depBound h)

private theorem mulMemDep_2 {H : Submodule K (idealMvPowerSeries K dep)} {x y : idealMvPowerSeries K dep} {g g' : ℝ}
    (hx : x ∈ H * submoduleDep p dep K ω g) (hy : y ∈ submoduleDep p dep K ω g') :
    x * y ∈ H * submoduleDep p dep K ω (g + g') := by
  have h : H * submoduleDep p dep K ω g * submoduleDep p dep K ω g' ≤ H * submoduleDep p dep K ω (g + g') := by
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun _ ha _ hb => mulMemDep ha hb)
  exact h (Submodule.mul_mem_mul hx hy)

private theorem prodMemDep {c : ℝ} :
    ∀ {m : ℕ} {a : Fin m → idealMvPowerSeries K dep}, (∀ i, a i ∈ submoduleDep p dep K ω c) →
      ∏ i, a i ∈ submoduleDep p dep K ω (m * c)
  | 0, _, _ => by
    rw [Fin.prod_univ_zero, Nat.cast_zero, zero_mul]
    exact depMembership_2 le_rfl
  | m + 1, a, ha => by
    rw [Fin.prod_univ_succ, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact mulMemDep (ha 0) (prodMemDep fun i => ha i.succ)

private theorem depMembership_11 {H : Submodule K (idealMvPowerSeries K dep)} {c : ℝ} :
    ∀ {m : ℕ} {a b : Fin m → idealMvPowerSeries K dep},
      (∀ i, a i ∈ submoduleDep p dep K ω c ∧ b i ∈ submoduleDep p dep K ω c ∧ a i - b i ∈ H * submoduleDep p dep K ω c) →
        ∏ i, a i - ∏ i, b i ∈ H * submoduleDep p dep K ω (m * c)
  | 0, _, _, _ => by simp
  | m + 1, a, b, h => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Nat.cast_succ, add_mul, one_mul]
    have key : a 0 * ∏ i : Fin m, a i.succ - b 0 * ∏ i : Fin m, b i.succ =
        (a 0 - b 0) * ∏ i : Fin m, a i.succ +
          (∏ i : Fin m, a i.succ - ∏ i : Fin m, b i.succ) * b 0 := by ring
    rw [key]
    refine Submodule.add_mem _ ?_ ?_
    · rw [add_comm]
      exact mulMemDep_2 (h 0).2.2 (prodMemDep fun i => (h i.succ).1)
    · exact mulMemDep_2 (depMembership_11 fun i => h i.succ) (h 0).2.1

end degrees

section grpOverPrimes_2
variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K]

omit [Fact p.Prime] in
private theorem aevalIdentityEqCoeff_3 {S : Type} [CommRing S] [Algebra K S] (z : Pt p L S) (l : L) :
    ev K (fun _ : L => 2) z ((aevalIdentity p _ K l).coeff 0) = (z l).coeff 0 :=
  depEqCoeff z ⟨(l, 0), two_pos⟩

omit [Fact p.Prime] in
private theorem depIdentity_4 (l : L) :
    grpOver p (fun _ : L => 2) K (X l) = (aevalIdentity p (fun _ : L => 2) K l).coeff 0 ^ p := by
  simp [grpOver]

private theorem elimInrTwoPosEq (ω : L → ℝ) (l : L) {a : ProjectiveVarietiesCondition fun _ : L => 2}
    (ha : a ∈ ((aevalIdentity p (fun _ : L => 2) K l).coeff 0 ^ p).support) : asIdealEqP p ω a = ω l := by
  obtain ⟨v, hvImpl⟩ : ∃ v : elimInr (fun _ : L => 2), v = ⟨(l, 0), two_pos⟩ := ⟨_, rfl⟩
  have hu : (aevalIdentity p (fun _ : L => 2) K l).coeff 0 = X v := by
    subst hvImpl
    rfl
  rw [hu, X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  unfold asIdealEqP
  rw [Finsupp.weight_single, nsmul_eq_mul]
  subst hvImpl
  simp only [natDegreeBound]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  field_simp
  ring

private theorem depMembership_4 (ω : L → ℝ) (l : L) :
    grpOver p (fun _ : L => 2) K (X l) ∈ submoduleDep p _ K ω (ω l) := by
  rw [depIdentity_4]
  exact depIffSupport.2 fun a ha => (elimInrTwoPosEq ω l ha).le

private theorem coeffMemAdd {κ : Type} (r : Pt p κ (idealMvPowerSeries K fun _ : L => 2)) (q : κ)
    {k : ℕ} (hk : 1 ≤ k) : (r q).coeff 0 ^ p ∈ submoduleInProof_15 p K 2 k r := by
  have hle : (aevalIdentity p (fun _ : κ => 2) K q).coeff 0 ^ p ∈ submoduleDep p _ K 1 k :=
    depIffSupport.2 fun a ha => (elimInrTwoPosEq 1 q ha).trans_le
      (by rw [Pi.one_apply]; exact_mod_cast hk)
  have hgeImpl : (aevalIdentity p (fun _ : κ => 2) K q).coeff 0 ^ p ∈ submoduleDep_3 p _ K 1 1 :=
    depIffSupport_3.2 fun a ha => (elimInrTwoPosEq 1 q ha).ge
  refine Submodule.mem_map.2 ⟨_, Submodule.mem_inf.2 ⟨hgeImpl, hle⟩, ?_⟩
  rw [AlgHom.toLinearMap_apply, map_pow, aevalIdentityEqCoeff_3]

private theorem unfoldSubmoduleLe {κ : Type} (r : Pt p κ (idealMvPowerSeries K fun _ : L => 2)) {k k' : ℕ} (h : k ≤ k') :
    submoduleInProof_15 p K 2 k r ≤ submoduleInProof_15 p K 2 k' r :=
  Submodule.map_mono (inf_le_inf_left _ (depBound (by exact_mod_cast h)))

variable [CharP K p]

private theorem grpOverMemSubmoduleDep_23 (hCF : PrimeCharPCondition_42) (F : MvPolynomial L ℤ) :
    grpOver p (fun _ : L => 2) K (map (Int.castRingHom K) F) ∈ submoduleDep p _ K 1 F.totalDegree := by
  obtain ⟨hdegImpl, hEqInProof_34, -⟩ := hCF p K L F
  have h := powMemDep (hdegImpl F.totalDegree 1 1 le_rfl zero_le_one fun _ => le_rfl).1 p
  rw [← hEqInProof_34]
  change (wittVector_20 p K F).coeff 0 ^ p ∈ _
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  convert h using 1
  field_simp

end grpOverPrimes_2

private theorem addBound_719 {G G' : ℕ → ℕ} (hL : Arithmetic.V.EffectiveForm.Lift G G') (g : ℕ) :
    g * (g * (1 + g) + g + g + 1) + g + 1 ≤ G' g := by
  have hidImpl : id ≤ G := fun b => (Nat.le_add_right b 2).trans
    ((Nat.le_self_pow (by omega) _).trans (hL.1.2 b))
  have hpowImpl : g + 1 ≤ (g + 2) ^ g :=
    (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left (by omega) g)
  calc g * (g * (1 + g) + g + g + 1) + g + 1 ≤ (g + 1) * (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ g * (g + 2) ^ 2 := Nat.mul_le_mul_right _ hpowImpl
    _ = (g + 2) ^ (g + 2) := (pow_add _ _ _).symm
    _ ≤ G g := hL.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le hidImpl 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hL.2 g

section dataAt
variable {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem subgroupMemSubmoduleDep_2 {Q : Type} {dep : Q → ℕ} {H : Submodule K (idealMvPowerSeries K dep)}
    {a e k subalgebraMatrixOfReal : ℕ} {subgroupInProof_8 subringInProof_18 MatrixIffCondition U mulEqOneCommIsNilpotent Y B : idealMvPowerSeries K dep}
    (hMvPolynomialEqZero : subgroupInProof_8 ∈ submoduleDep p dep K 1 1) (hSubringMemDep : subringInProof_18 ∈ submoduleDep p dep K 1 1) (hxu : mulEqOneCommIsNilpotent ∈ submoduleDep p dep K 1 1)
    (hDe : MatrixIffCondition ∈ submoduleDep p dep K 1 subalgebraMatrixOfReal) (hY : Y ∈ submoduleDep p dep K 1 k) (hB : B ∈ submoduleDep p dep K 1 k)
    (h₀ : subgroupInProof_8 - subringInProof_18 * MatrixIffCondition ∈ H) (h₁ : U - mulEqOneCommIsNilpotent ^ a * subgroupInProof_8 ^ e ∈ H)
    (hK : MatrixIffCondition ^ e * (Y - mulEqOneCommIsNilpotent ^ a * B) ∈ H * submoduleDep p dep K 1 k) :
    subgroupInProof_8 ^ e * Y - U * B ∈ H * submoduleDep p dep K 1 (e * (1 + subalgebraMatrixOfReal) + a + k + 1) := by
  have hc : (0 : ℝ) ≤ 1 + subalgebraMatrixOfReal := by positivity
  have hE : (e : ℝ) ≤ e * (1 + subalgebraMatrixOfReal) := by nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e),
    (Nat.cast_nonneg subalgebraMatrixOfReal : (0 : ℝ) ≤ subalgebraMatrixOfReal)]
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hpowImpl : subgroupInProof_8 ^ e - (subringInProof_18 * MatrixIffCondition) ^ e ∈ H * submoduleDep p dep K 1 (e * (1 + subalgebraMatrixOfReal)) := by
    have h := depMembership_11 (m := e) (a := fun _ => subgroupInProof_8) (b := fun _ => subringInProof_18 * MatrixIffCondition) fun _ =>
      ⟨depBound (by linarith [(Nat.cast_nonneg subalgebraMatrixOfReal : (0 : ℝ) ≤ subalgebraMatrixOfReal)]) hMvPolynomialEqZero, mulMemDep hSubringMemDep hDe,
        xMemSubmoduleDep_4 hc h₀⟩
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  have hdiff : Y - mulEqOneCommIsNilpotent ^ a * B ∈ submoduleDep p dep K 1 (a + k) := by
    refine Submodule.sub_mem _ (depBound (by linarith) hY) ?_
    simpa using mulMemDep (powMemDep hxu a) hB
  have key : subgroupInProof_8 ^ e * Y - U * B = (subgroupInProof_8 ^ e - (subringInProof_18 * MatrixIffCondition) ^ e) * (Y - mulEqOneCommIsNilpotent ^ a * B) +
      MatrixIffCondition ^ e * (Y - mulEqOneCommIsNilpotent ^ a * B) * subringInProof_18 ^ e - (U - mulEqOneCommIsNilpotent ^ a * subgroupInProof_8 ^ e) * B := by ring
  rw [key]
  refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact submoduleDepBound_2 (by linarith) (mulMemDep_2 hpowImpl hdiff)
  · exact submoduleDepBound_2 (by linarith) (mulMemDep_2 hK (powMemDep hSubringMemDep e))
  · exact submoduleDepBound_2 (by linarith) (mulMemDep_2 (xMemSubmoduleDep_4 le_rfl h₁) hB)

variable [CharP K p]

private theorem submoduleSubfieldLeSubmodule [Finite ι] (hCF : PrimeCharPCondition_42) (overInProof_24 : InjectiveSubmoduleDepCondition p K 2)
    {Q κ' : Type} [Finite Q] {ρ : κ → MvPolynomial ι ℤ} {f : ι → Q} (hf : Function.Injective f)
    {f' : κ → κ'} (hf' : Function.Injective f') (r' : Pt p κ' (MatrixCoeffCarrier K 2 Q))
    (hr' : ∀ b, r' (f' b) = aeval (fun l => aevalIdentity p _ K (f l)) (ρ b)) (k : ℕ) :
    (submoduleSubfield_9 p K ρ k).map (pull p K 2 f).toLinearMap ≤ submoduleInProof_15 p K 2 k r' * submoduleDep p _ K 1 k := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite Q
  rw [submoduleSubfield_9, Submodule.map_mul]
  refine mul_le_mul' ((overInProof_24 f hf).2.2.2.2 f' _ r' k hf' fun b j hj => ?_)
    (Submodule.map_le_iff_le_comap.2 fun A hA => (overInProof_24 f hf).1 1 k A hA)
  rw [WittVector.map_coeff, hr']
  exact (hCF p K ι (ρ b)).2.2 _ (fun l => aevalIdentity p _ K (f l)) j hj

private theorem coeffEqGrpOver (hCF : PrimeCharPCondition_42) {d : ℕ} {ρ : κ → MvPolynomial ι ℤ}
    {E : MvPolynomial ι ℤ} {u : ι} {a e : ℕ}
    (r' : Pt p ((κ ⊕ Fin 2) × Fin d) (MatrixCoeffCarrier K 2 ((ι ⊕ Fin 3) × Fin d)))
    (hr' : ∀ q, r' q = aeval (fun l => aevalIdentity p _ K (l, q.2)) (mvPolynomialInProof_153 ρ E u a e q.1))
    (q : κ ⊕ Fin 2) (i : Fin d) :
    (r' (q, i)).coeff 0 ^ p =
      grpOver p _ K (map (Int.castRingHom K) (rename (fun l => (l, i)) (mvPolynomialInProof_153 ρ E u a e q))) := by
  rw [hr', show (fun l => aevalIdentity p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (l, i)) =
    aevalIdentity p _ K ∘ fun l => (l, i) from rfl, ← aeval_rename]
  exact (hCF p K _ _).2.1

private theorem grpOverMemSubmodule_16 [Finite ι] (hCF : PrimeCharPCondition_42) (overInProof_24 : InjectiveSubmoduleDepCondition p K 2) {d : ℕ}
    {ρ : κ → MvPolynomial ι ℤ} {E : MvPolynomial ι ℤ} {u : ι} {a e k k' : ℕ}
    (r' : Pt p ((κ ⊕ Fin 2) × Fin d) (MatrixCoeffCarrier K 2 ((ι ⊕ Fin 3) × Fin d)))
    (hr' : ∀ q, r' q = aeval (fun l => aevalIdentity p _ K (l, q.2)) (mvPolynomialInProof_153 ρ E u a e q.1))
    (hk : k + 1 ≤ k') (i : Fin d) {Y B : MatrixCoeffCarrier K 2 ι}
    (hY : Y ∈ submoduleDep p _ K 1 k) (hB : B ∈ submoduleDep p _ K 1 k)
    (hK : mvPolynomialSubfield p K E ^ e * (Y - mvPolynomialSubfield p K (X u) ^ a * B) ∈ submoduleSubfield_9 p K ρ k) :
    grpOver p _ K (X (.inr 1, i)) ^ e * pull p K 2 (fun l => (.inl l, i)) Y -
            grpOver p _ K (X (.inr 2, i)) * pull p K 2 (fun l => (.inl l, i)) B ∈
      submoduleInProof_15 p K 2 k' r' * submoduleDep p _ K 1 (e * (1 + E.totalDegree) + a + k + 1) := by
  have := Fintype.ofFinite ι
  set f : ι → (ι ⊕ Fin 3) × Fin d := fun l => (.inl l, i) with eNNReal_17
  have hf : Function.Injective f := fun l l' h => Sum.inl_injective (congrArg Prod.fst h)
  have hP := overInProof_24 f hf
  have hDe : pull p K 2 f (grpOver p _ K (map (Int.castRingHom K) E)) =
      grpOver p _ K (map (Int.castRingHom K) (rename (fun l => (l, i)) (rename Sum.inl E))) := by
    rw [hP.2.2.2.1, rename_rename, map_rename]
    rfl
  have hxu : pull p K 2 f (grpOver p _ K (X u)) = grpOver p _ K (X (.inl u, i)) := by
    rw [hP.2.2.2.1, rename_X]
  have honeImpl : ∀ l, grpOver p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (X l) ∈ submoduleDep p _ K 1 1 :=
    fun l => depMembership_4 1 l
  have hk1Impl : 1 ≤ k' := by omega
  rw [(hCF p K ι E).2.1, (hCF p K ι (X u)).2.1, map_X] at hK
  refine subgroupMemSubmoduleDep_2 (honeImpl _) (honeImpl (.inr 0, i)) (hxu ▸ honeImpl _)
    (hP.1 1 _ _ (grpOverMemSubmoduleDep_23 hCF E)) (hP.1 1 _ _ hY) (hP.1 1 _ _ hB) ?_ ?_ ?_
  · rw [hDe]
    convert coeffMemAdd r' (.inr 0, i) hk1Impl using 1
    rw [coeffEqGrpOver hCF r' hr']
    simp [mvPolynomialInProof_153]
  · rw [hxu]
    convert coeffMemAdd r' (.inr 1, i) hk1Impl using 1
    rw [coeffEqGrpOver hCF r' hr']
    simp [mvPolynomialInProof_153]
  · have h := submoduleSubfieldLeSubmodule hCF overInProof_24 hf (f' := fun b => (.inl b, i))
      (fun b b' h => Sum.inl_injective (congrArg Prod.fst h)) r'
      (fun b => by rw [hr']; exact aeval_rename _ _ _) k (Submodule.mem_map_of_mem hK)
    simp only [AlgHom.toLinearMap_apply, map_mul, map_pow, map_sub] at h
    exact mul_le_mul' (unfoldSubmoduleLe r' (by omega)) le_rfl h

end dataAt

section product
variable {ι κ : Type} [Finite ι] {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem grpOverMemSubmoduleDep_24 (hCF : PrimeCharPCondition_42) (overInProof_24 : InjectiveSubmoduleDepCondition p K 2) {d : ℕ}
    {ρ : κ → MvPolynomial ι ℤ} {E : MvPolynomial ι ℤ} {u : ι} {a e k k' : ℕ}
    (r' : Pt p ((κ ⊕ Fin 2) × Fin d) (MatrixCoeffCarrier K 2 ((ι ⊕ Fin 3) × Fin d)))
    (hr' : ∀ q, r' q = aeval (fun l => aevalIdentity p _ K (l, q.2)) (mvPolynomialInProof_153 ρ E u a e q.1))
    (hk' : d * (e * (1 + E.totalDegree) + a + k + 1) + k + 1 ≤ k')
    (τ : ι ⊕ Fin 3 → ℝ) (γ' γ₀ : ℝ) (Y B : Fin d → MatrixCoeffCarrier K 2 ι)
    (hSubmoduleDepMembership : ∀ i, Y i ∈ submoduleDep p _ K (τ ∘ .inl) γ' ∧ Y i ∈ submoduleDep p _ K 1 k ∧ B i ∈ submoduleDep p _ K 1 k ∧
      mvPolynomialSubfield p K E ^ e * (Y i - mvPolynomialSubfield p K (X u) ^ a * B i) ∈ submoduleSubfield_9 p K ρ k)
    (hγ : d * (γ' + e * τ (.inr 1)) ≤ γ₀) :
    ∏ i, grpOver p _ K (X (.inr 1, i)) ^ e * pull p K 2 (fun l => (.inl l, i)) (Y i) ∈
      submoduleDep p _ K 1 k' ⊓ submoduleDep p _ K (fun q : (ι ⊕ Fin 3) × Fin d => τ q.1) γ₀ ⊓
        (Submodule.span K {(∏ i, grpOver p _ K (X (.inr 2, i))) ^ 1} ⊔ submoduleInProof_15 p K 2 k' r') *
          submoduleDep p _ K 1 k' := by
  have := Fintype.ofFinite ι
  set f : Fin d → ι → (ι ⊕ Fin 3) × Fin d := fun i l => (.inl l, i) with eNNReal_17
  have hf : ∀ i, Function.Injective (f i) :=
    fun i l l' h => Sum.inl_injective (congrArg Prod.fst h)
  set c : ℝ := e * (1 + E.totalDegree) + a + k + 1 with hc
  have hk'' : (d : ℝ) * c + k + 1 ≤ k' := by
    have h := (Nat.cast_le (α := ℝ)).2 hk'
    push_cast at h
    linarith
  have he1 : (e : ℝ) ≤ e * (1 + E.totalDegree) := by
    nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e),
      (Nat.cast_nonneg E.totalDegree : (0 : ℝ) ≤ E.totalDegree)]
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have honeImpl : ∀ l, grpOver p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (X l) ∈ submoduleDep p _ K 1 1 :=
    fun l => depMembership_4 1 l
  have hY' : ∀ i, pull p K 2 (f i) (Y i) ∈ submoduleDep p _ K 1 k :=
    fun i => (overInProof_24 _ (hf i)).1 1 _ _ (hSubmoduleDepMembership i).2.1
  have hB' : ∀ i, pull p K 2 (f i) (B i) ∈ submoduleDep p _ K 1 k :=
    fun i => (overInProof_24 _ (hf i)).1 1 _ _ (hSubmoduleDepMembership i).2.2.1
  have hA : ∀ i, grpOver p _ K (X (.inr 1, i)) ^ e * pull p K 2 (f i) (Y i) ∈ submoduleDep p _ K 1 c :=
    fun i => depBound (g := e + k) (by linarith)
      (by simpa using mulMemDep (powMemDep (honeImpl (.inr 1, i)) e) (hY' i))
  have hBBound_6 : ∀ i, grpOver p _ K (X (.inr 2, i)) * pull p K 2 (f i) (B i) ∈ submoduleDep p _ K 1 c :=
    fun i => depBound (by linarith) (mulMemDep (honeImpl _) (hB' i))
  have hdiff := depMembership_11 (H := submoduleInProof_15 p K 2 k' r') fun i => ⟨hA i, hBBound_6 i,
    grpOverMemSubmodule_16 hCF overInProof_24 r' hr' (by omega) i (hSubmoduleDepMembership i).2.1 (hSubmoduleDepMembership i).2.2.1 (hSubmoduleDepMembership i).2.2.2⟩
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact depBound (by nlinarith) (prodMemDep hA)
  · have hCardIdentity_10 : ∀ i, (fun q : (ι ⊕ Fin 3) × Fin d => τ q.1) ∘ f i = τ ∘ Sum.inl := fun _ => rfl
    have h := prodMemDep (c := e * τ (.inr 1) + γ') fun i =>
      mulMemDep (powMemDep (depMembership_4 (fun q : (ι ⊕ Fin 3) × Fin d => τ q.1) (.inr 1, i)) e)
        ((overInProof_24 _ (hf i)).1 (fun q => τ q.1) _ _ ((hCardIdentity_10 i).symm ▸ (hSubmoduleDepMembership i).1))
    exact depBound (by linarith) h
  · have h₁ : ∏ i, grpOver p _ K (X (.inr 2, i)) * pull p K 2 (f i) (B i) ∈
        (Submodule.span K {(∏ i, grpOver p _ K (X (.inr 2, i))) ^ 1} ⊔ submoduleInProof_15 p K 2 k' r') *
          submoduleDep p _ K 1 k' := by
      rw [Finset.prod_mul_distrib]
      have hle : Submodule.span K {(∏ i, grpOver p _ K (X (.inr 2, i))) ^ 1} *
          submoduleDep p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K 1 (d * k) ≤
          (Submodule.span K {(∏ i, grpOver p _ K (X (.inr 2, i))) ^ 1} ⊔ submoduleInProof_15 p K 2 k' r') *
            submoduleDep p _ K 1 k' :=
        mul_le_mul' le_sup_left (depBound (by nlinarith))
      exact hle (Submodule.mul_mem_mul (by rw [pow_one]; exact Submodule.mem_span_singleton_self _)
        (prodMemDep hB'))
    have h₂ := mul_le_mul' (le_sup_right (a := Submodule.span K
      {(∏ i, grpOver p _ K (X (.inr 2, i))) ^ 1})) (depBound (g' := (k' : ℝ)) (by nlinarith)) hdiff
    convert Submodule.add_mem _ h₁ h₂ using 1
    ring

end product

theorem hkHsize : LiftCondition_127 := by
  intro hT hCF G G' hL ι κ _ _ ρ E u d a e k g hg hE k' hk' p _ K _ _ τ γ' γ Y B hSubmoduleDepMembership hγ
  have overInProof_24 : InjectiveSubmoduleDepCondition p K 2 := (hT p K 2).2.2.2.1
  have hsize : d * (e * (1 + E.totalDegree) + a + k + 1) + k + 1 ≤ k' := by
    refine le_trans ?_ ((addBound_719 hL g).trans hk')
    gcongr <;> omega
  simp only [Arithmetic.null, bot_sup_eq, sup_bot_eq, iInf_const]
  exact grpOverMemSubmoduleDep_24 hCF overInProof_24 _ (fun _ => rfl) hsize τ γ' (γ 0) Y B hSubmoduleDepMembership hγ

end Arithmetic.CurveReduction.EffectiveFormImpl
