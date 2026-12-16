module
public import P.EffectiveFunctionFields.BirationalPresentations.LiftCondition4

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction.EffectiveFormImpl
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.EffectiveForm

variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K]

private def elimInr_27 (i : ι) : elimInr fun _ : ι => 2 := ⟨(i, 0), Nat.two_pos⟩

private theorem injectiveElimInr_11 : Function.Injective (elimInr_27 (ι := ι)) := fun i j h => by
  simpa [elimInr_27] using congrArg (fun v : elimInr fun _ : ι => 2 => v.1.1) h

variable (K) in
private def mvPolynomialInProof_907 {σ : Type} (f : σ → ι) : MvPolynomial σ ℤ →+* idealMvPowerSeries K fun _ : ι => 2 :=
  (aeval fun s => (X (elimInr_27 (f s)) : idealMvPowerSeries K fun _ : ι => 2)).toRingHom

private theorem finsuppIdentity_124 (i : ι) (k : ℕ) :
    asIdealEqP p 1 (Finsupp.single (elimInr_27 i) k) = k / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [asIdealEqP, Finsupp.weight_single]
  simp only [natDegreeBound, elimInr_27, Pi.one_apply, one_mul, nsmul_eq_mul, zero_add, pow_one]
  field_simp

private theorem finsuppIdentity_5 {σ : Type} (f : σ → ι) (n : σ →₀ ℕ) :
    asIdealEqP p 1 (n.mapDomain fun s => elimInr_27 (f s)) = n.degree / p := by
  induction n using Finsupp.induction_linear with
  | zero => simp [asIdealEqP]
  | add n n' hn hn' => rw [Finsupp.mapDomain_add, mLeAdd, hn, hn', map_add]; push_cast; ring
  | single s k => rw [Finsupp.mapDomain_single, finsuppIdentity_124, Finsupp.degree_single]

omit [Fact p.Prime] in
private theorem mvPolynomialEqRename {σ : Type} (f : σ → ι) (c : MvPolynomial σ ℤ) :
    mvPolynomialInProof_907 K f c = rename (fun s => elimInr_27 (f s)) (map (Int.castRingHom K) c) := by
  induction c using MvPolynomial.induction_on with
  | C n => simp [mvPolynomialInProof_907]
  | add c c' hc hc' => rw [map_add, hc, hc', map_add, map_add]
  | mul_X c s hc => rw [map_mul, map_mul, map_mul, hc]; simp [mvPolynomialInProof_907]

private theorem mvPolynomialMemSubmoduleDep_9 {σ : Type} {f : σ → ι} (hf : Function.Injective f)
    (c : MvPolynomial σ ℤ) : mvPolynomialInProof_907 K f c ∈ submoduleDep p _ K 1 (c.totalDegree / p) := by
  classical
  refine depIffSupport.2 fun a ha => ?_
  rw [mvPolynomialEqRename, support_rename_of_injective (f := fun s => elimInr_27 (f s))
    (injectiveElimInr_11.comp hf)] at ha
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 ha
  rw [finsuppIdentity_5]
  gcongr
  exact_mod_cast le_totalDegree (support_map_subset _ _ hn)

private theorem coeffEqMvPolynomial_20 (f : MvPolynomial ι ℤ) :
    (wittVector_20 p K f).coeff 0 = mvPolynomialInProof_907 K id f := by
  have h := DFunLike.congr_fun
    (comp_aeval (R := ℤ) (aevalIdentity p (fun _ : ι => 2) K)
      (WittVector.constantCoeff (p := p)).toIntAlgHom) f
  refine (WittVector.constantCoeff_apply _).symm.trans (h.trans ?_)
  simp [mvPolynomialInProof_907, aevalIdentity, elimInr_27, WittVector.constantCoeff_apply]
  rfl

private theorem evalEqCoeff_8 (𝒟 : NormedAddCommGroupInnerProduct ι) (l : {l // l ∉ 𝒟.T}) :
    (wittVector_20 p K (𝒟.rel l)).coeff 0 =
      (𝒟.ν l).eval₂ (mvPolynomialInProof_907 K Subtype.val) (X (elimInr_27 l.1)) := by
  rw [coeffEqMvPolynomial_20, NormedAddCommGroupInnerProduct.rel, evalAeval, Polynomial.hom_eval₂]
  congr 1
  · exact MvPolynomial.ringHom_ext (fun n => by simp [mvPolynomialInProof_907]) fun i => by simp [mvPolynomialInProof_907]
  · simp [mvPolynomialInProof_907]

private theorem leadEqMvPolynomial [Fintype ι] [DecidableEq ι] (𝒟 : NormedAddCommGroupInnerProduct ι) (g : ℕ) :
    mvPolynomialSubfield p K 𝒟.lead ^ g = ∏ l, mvPolynomialInProof_907 K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p) := by
  rw [mvPolynomialSubfield, coeffEqMvPolynomial_20, NormedAddCommGroupInnerProduct.lead, map_prod, ← pow_mul, ← Finset.prod_pow,
    mul_comm p g]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [mvPolynomialInProof_907, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
  rfl

private theorem monomialMemRestrictSupport_2 {σ : Type} {f : σ → ι} (hf : Function.Injective f)
    (u : ι) (m : ProjectiveVarietiesCondition fun _ : ι => 2) (ν : Polynomial (MvPolynomial σ ℤ)) :
    monomial m (1 : K) * ν.eval₂ (mvPolynomialInProof_907 K f) (X (elimInr_27 u)) ∈ restrictSupport K
      {a | ∃ i, ∃ n ∈ (ν.coeff i).support,
        a = m + n.mapDomain (fun s => elimInr_27 (f s)) + Finsupp.single (elimInr_27 u) i} := by
  classical
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mem_restrictSupport_iff]
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul _ _ ha)
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hc)
  rw [mvPolynomialEqRename, support_rename_of_injective (f := fun s => elimInr_27 (f s))
    (injectiveElimInr_11.comp hf)] at hc₁
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hc₁
  rw [X_pow_eq_monomial] at hc₂
  rw [Finset.mem_singleton.1 (support_monomial_subset hb),
    Finset.mem_singleton.1 (support_monomial_subset hc₂)]
  exact ⟨i, n, support_map_subset _ _ hn, by rw [add_assoc]⟩

private theorem eraseLeAdd {σ : Type} (f : σ → ι) (u : ι) (m : ProjectiveVarietiesCondition fun _ : ι => 2)
    (n : σ →₀ ℕ) (i : ℕ) {D : ℝ} {b : ℕ} (hm : asIdealEqP p 1 m ≤ D) (hn : n.degree + i ≤ b * p) :
    asIdealEqP p 1 (m.erase (elimInr_27 u) + n.mapDomain (fun s => elimInr_27 (f s)) +
      Finsupp.single (elimInr_27 u) i) ≤ D + b := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hsplit := congrArg (asIdealEqP p 1) (Finsupp.single_add_erase (elimInr_27 u) m)
  rw [mLeAdd, finsuppIdentity_124] at hsplit
  have hk : (0 : ℝ) ≤ m (elimInr_27 u) / p := by positivity
  have hn' : ((n.degree : ℝ) + i) / p ≤ b := by
    rw [div_le_iff₀ hp]
    exact_mod_cast hn
  rw [mLeAdd, mLeAdd, finsuppIdentity_5, finsuppIdentity_124, add_assoc, ← add_div]
  linarith

private def replace {σ : Type} (f : σ → ι) (u : ι) (B : idealMvPowerSeries K fun _ : ι => 2)
    (P : ℕ → Polynomial (MvPolynomial σ ℤ)) : idealMvPowerSeries K fun _ : ι => 2 :=
  ∑ m ∈ B.support, B.coeff m • (monomial (m.erase (elimInr_27 u)) (1 : K) *
    (P (m (elimInr_27 u))).eval₂ (mvPolynomialInProof_907 K f) (X (elimInr_27 u)))

private theorem replaceMemRestrictSupport {σ : Type} {f : σ → ι} (hf : Function.Injective f) (u : ι)
    (B : idealMvPowerSeries K fun _ : ι => 2) (P : ℕ → Polynomial (MvPolynomial σ ℤ)) :
    replace f u B P ∈ restrictSupport K {a | ∃ m ∈ B.support, ∃ i,
      ∃ n ∈ ((P (m (elimInr_27 u))).coeff i).support, a = m.erase (elimInr_27 u) +
        n.mapDomain (fun s => elimInr_27 (f s)) + Finsupp.single (elimInr_27 u) i} :=
  Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (restrictSupport_mono K
    (by rintro _ ⟨i, n, hn, ha⟩; exact ⟨m, hm, i, n, hn, ha⟩) (monomialMemRestrictSupport_2 hf u _ _))

private theorem replaceMemSubmoduleDep {σ : Type} {f : σ → ι} (hf : Function.Injective f) (u : ι)
    {B : idealMvPowerSeries K fun _ : ι => 2} {P : ℕ → Polynomial (MvPolynomial σ ℤ)} {D : ℝ} {b : ℕ}
    (hB : B ∈ submoduleDep p _ K 1 D) (hP : ∀ m ∈ B.support, ∀ i,
      ∀ n ∈ ((P (m (elimInr_27 u))).coeff i).support, n.degree + i ≤ b * p) :
    replace f u B P ∈ submoduleDep p _ K 1 (D + b) := by
  refine depIffSupport.2 fun a ha => ?_
  obtain ⟨m, hm, i, n, hn, rfl⟩ := (mem_restrictSupport_iff K).1 (replaceMemRestrictSupport hf u B P) ha
  exact eraseLeAdd f u m n i (depIffSupport.1 hB m hm) (hP m hm i n hn)

private theorem depBound {γ γ' : ℝ} (h : γ ≤ γ') :
    submoduleDep p (fun _ : ι => 2) K 1 γ ≤ submoduleDep p _ K 1 γ' :=
  fun _ hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

private theorem submoduleDepBound_2 {H : Submodule K (idealMvPowerSeries K fun _ : ι => 2)} {γ γ' : ℝ} (h : γ ≤ γ') :
    H * submoduleDep p _ K 1 γ ≤ H * submoduleDep p _ K 1 γ' :=
  mul_le_mul' le_rfl (depBound h)

private theorem mulMemDep_2 {H : Submodule K (idealMvPowerSeries K fun _ : ι => 2)} {x y : idealMvPowerSeries K fun _ : ι => 2}
    {γ γ' : ℝ} (hx : x ∈ H * submoduleDep p _ K 1 γ) (hy : y ∈ submoduleDep p _ K 1 γ') :
    x * y ∈ H * submoduleDep p _ K 1 (γ + γ') := by
  refine Submodule.mul_induction_on hx (fun h hh d hd => ?_) fun u u' hu hu' => ?_
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul hh (mulMemDep hd hy)
  · rw [add_mul]
    exact add_mem hu hu'

private theorem polynomialEqNatDegree (hpowImpl : PolynomialMvPolynomialCondition_16) {σ : Type} {f : σ → ι}
    (hf : Function.Injective f) (u : ι) (hu : ∀ s, f s ≠ u) {g : ℕ}
    {ν : Polynomial (MvPolynomial σ ℤ)} (hν : NatDegreeBoundedDegreeCondition g ν) (hN : 0 < ν.natDegree) {D : ℝ}
    {B : idealMvPowerSeries K fun _ : ι => 2} (hB : B ∈ submoduleDep p _ K 1 D)
    (he : ∀ m ∈ B.support, m (elimInr_27 u) ≤ g * p) :
    ∃ Q R : idealMvPowerSeries K fun _ : ι => 2, mvPolynomialInProof_907 K f ν.leadingCoeff ^ (g * p) * B =
      Q * ν.eval₂ (mvPolynomialInProof_907 K f) (X (elimInr_27 u)) + R ∧ Q ∈ submoduleDep p _ K 1 (D + (g * (g + 2) : ℕ)) ∧
      R ∈ submoduleDep p _ K 1 (D + (g * (g + 2) : ℕ)) ∧ ∀ a ∈ R.support, a (elimInr_27 u) < ν.natDegree ∧
        ∃ m ∈ B.support, ∀ w, w ≠ u → (∀ s, f s ≠ w) → a (elimInr_27 w) = m (elimInr_27 w) := by
  classical
  have hdivImpl : ∀ j, ∃ q r : Polynomial (MvPolynomial σ ℤ), j ≤ g * p →
      Polynomial.C ν.leadingCoeff ^ (g * p) * Polynomial.X ^ j = q * ν + r ∧
        r.natDegree < ν.natDegree ∧ q.natDegree ≤ j ∧
        ∀ k, Bounded (g * p * (g + 1)) (q.coeff k) ∧ Bounded (g * p * (g + 1)) (r.coeff k) := by
    intro j
    by_cases hj : j ≤ g * p
    · obtain ⟨q, r, h₁, h₂, h₃, h₄, -⟩ := hpowImpl σ g (g * p) j ν hν hN hj
      exact ⟨q, r, fun _ => ⟨h₁, h₂, h₃, h₄⟩⟩
    · exact ⟨0, 0, fun h => absurd h hj⟩
  choose q r hqr using hdivImpl
  have hgp : g ≤ g * p := Nat.le_mul_of_pos_right g (Fact.out : p.Prime).pos
  have hsize : g * p * (g + 1) + g * p = g * (g + 2) * p := by ring
  have hNeInProof : ∀ (P : Polynomial (MvPolynomial σ ℤ)) i n, n ∈ (P.coeff i).support →
      i ≤ P.natDegree := fun P i n hn =>
    Polynomial.le_natDegree_of_ne_zero fun h0 => by simp [h0] at hn
  have hcoefImpl : ∀ (P : Polynomial (MvPolynomial σ ℤ)) i n, n ∈ (P.coeff i).support →
      Bounded (g * p * (g + 1)) (P.coeff i) → n.degree ≤ g * p * (g + 1) := fun P i n hn hb =>
    (le_totalDegree hn).trans hb.1
  refine ⟨replace f u B q, replace f u B r, ?_, replaceMemSubmoduleDep hf u hB fun m hm i n hn => ?_,
    replaceMemSubmoduleDep hf u hB fun m hm i n hn => ?_, fun a ha => ?_⟩
  · conv_lhs => rw [as_sum B]
    rw [replace, replace, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : monomial m (B.coeff m) = C (B.coeff m) * monomial
        (m.erase (elimInr_27 u) + Finsupp.single (elimInr_27 u) (m (elimInr_27 u))) 1 := by
      rw [C_mul_monomial, mul_one, add_comm, Finsupp.single_add_erase]
    have key := congrArg (Polynomial.eval₂ (mvPolynomialInProof_907 K f) (X (elimInr_27 u))) (hqr _ (he m hm)).1
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_C, Polynomial.eval₂_X] at key
    rw [hm', monomial_add_single, smul_eq_C_mul, smul_eq_C_mul]
    linear_combination (C (B.coeff m) * monomial (m.erase (elimInr_27 u)) (1 : K)) * key
  · have h₁ := hcoefImpl _ i n hn ((hqr _ (he m hm)).2.2.2 i).1
    have h₂ := (hNeInProof _ i n hn).trans (hqr _ (he m hm)).2.2.1
    linarith [he m hm]
  · have h₁ := hcoefImpl _ i n hn ((hqr _ (he m hm)).2.2.2 i).2
    have h₂ := (hNeInProof _ i n hn).trans_lt (hqr _ (he m hm)).2.1
    linarith [hν.1]
  · obtain ⟨m, hm, i, n, hn, rfl⟩ := (mem_restrictSupport_iff K).1 (replaceMemRestrictSupport hf u B r) ha
    have hrange : ∀ w, (∀ s, f s ≠ w) → elimInr_27 w ∉ Set.range fun s => elimInr_27 (f s) :=
      fun w hw ⟨s, hs⟩ => hw s (injectiveElimInr_11 hs)
    refine ⟨?_, m, hm, fun w hw hwf => ?_⟩
    · have hi := (hNeInProof _ i n hn).trans_lt (hqr _ (he m hm)).2.1
      simpa [Finsupp.mapDomain_of_notMem_range _ _ (hrange u hu)] using hi
    · have hvw : elimInr_27 u ≠ elimInr_27 w := fun h => hw (injectiveElimInr_11 h).symm
      simp [Finsupp.erase_ne hvw.symm, Finsupp.mapDomain_of_notMem_range _ _ (hrange w hwf), hvw]

private theorem sNeFractionalIdeal [Fintype ι] [DecidableEq ι] (hpowImpl : PolynomialMvPolynomialCondition_16) (𝒟 : NormedAddCommGroupInnerProduct ι)
    {g : ℕ} (hMinpolyIdentity_4 : 𝒟.SizedImpl g) {A : idealMvPowerSeries K fun _ : ι => 2} (hA : A ∈ submoduleDep p _ K 1 g)
    (s : Finset {l // l ∉ 𝒟.T}) : ∃ r : idealMvPowerSeries K fun _ : ι => 2,
      r ∈ submoduleDep p _ K 1 (g + s.card * (g * (g + 2)) : ℕ) ∧
      (∀ a ∈ r.support, ∀ l, (l ∈ s → a (elimInr_27 l.1) < (𝒟.ν l).natDegree) ∧
        (l ∉ s → a (elimInr_27 l.1) ≤ g * p)) ∧
      (∏ l ∈ s, mvPolynomialInProof_907 K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p)) * A - r ∈
        Submodule.span K (Set.range fun l => (wittVector_20 p K (𝒟.rel l)).coeff 0) *
          submoduleDep p _ K 1 (g + s.card * (g * (g + 2)) : ℕ) := by
  classical
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨A, by simpa using hA, fun a ha l => ⟨fun h => absurd h (Finset.notMem_empty _),
      fun _ => ?_⟩, by simp⟩
    have hsplit := congrArg (asIdealEqP p 1) (Finsupp.single_add_erase (elimInr_27 l.1) a)
    rw [mLeAdd, finsuppIdentity_124] at hsplit
    have h₀ := degreeNonneg (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one)
      (a.erase (elimInr_27 l.1))
    have hle : (a (elimInr_27 l.1) : ℝ) / p ≤ g := by linarith [depIffSupport.1 hA a ha]
    rw [div_le_iff₀ hp] at hle
    exact_mod_cast hle
  | insert l s hl ih =>
    obtain ⟨r, hr, hexpImpl, hmem⟩ := ih
    have hT : ∀ (w : {l // l ∉ 𝒟.T}) (t : 𝒟.T), (t : ι) ≠ w := fun w t h => w.2 (h ▸ t.2)
    obtain ⟨Q, R, hQR, hQ, hR, hRs⟩ := polynomialEqNatDegree hpowImpl Subtype.val_injective l.1 (hT l)
      (hMinpolyIdentity_4.bounded l) (hMinpolyIdentity_4.pos l) hr fun m hm => (hexpImpl m hm l).2 hl
    have hbound : ((g + s.card * (g * (g + 2)) : ℕ) : ℝ) + (g * (g + 2) : ℕ) =
        (g + (insert l s).card * (g * (g + 2)) : ℕ) := by
      rw [Finset.card_insert_of_notMem hl]
      push_cast
      ring
    refine ⟨R, hbound ▸ hR, fun a ha l' => ?_, ?_⟩
    · obtain ⟨hlt, m, hm, hmw⟩ := hRs a ha
      by_cases h : l' = l
      · subst h
        exact ⟨fun _ => hlt, fun h' => absurd (Finset.mem_insert_self _ _) h'⟩
      · rw [hmw l'.1 (fun h' => h (Subtype.ext h')) (hT l'), Finset.mem_insert]
        simpa [h] using hexpImpl m hm l'
    · have hρ : (𝒟.ν l).eval₂ (mvPolynomialInProof_907 K Subtype.val) (X (elimInr_27 l.1)) ∈
          Submodule.span K (Set.range fun l => (wittVector_20 p K (𝒟.rel l)).coeff 0) :=
        Submodule.subset_span ⟨l, evalEqCoeff_8 𝒟 l⟩
      have hlc : mvPolynomialInProof_907 K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p) ∈
          submoduleDep p _ K 1 (g * (g + 2) : ℕ) := by
        refine depBound ?_ (powMemDep (mvPolynomialMemSubmoduleDep_9 Subtype.val_injective _) _)
        have hd : ((𝒟.ν l).leadingCoeff.totalDegree : ℝ) ≤ g :=
          by exact_mod_cast ((hMinpolyIdentity_4.bounded l).2 _).1
        have hgp := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ g * p)
        rw [mul_div_assoc', div_le_iff₀ hp]
        push_cast
        nlinarith
      rw [Finset.prod_insert hl, ← hbound]
      rw [show mvPolynomialInProof_907 K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p) *
          (∏ l ∈ s, mvPolynomialInProof_907 K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p)) * A - R =
          ((∏ l ∈ s, mvPolynomialInProof_907 K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p)) * A - r) *
            mvPolynomialInProof_907 K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p) +
          (𝒟.ν l).eval₂ (mvPolynomialInProof_907 K Subtype.val) (X (elimInr_27 l.1)) * Q by linear_combination hQR]
      exact add_mem (mulMemDep_2 hmem hlc)
        (submoduleDepBound_2 (by simp) (Submodule.mul_mem_mul hρ hQ))

private theorem leAddRightLeSelfPowLe {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    g + g * (g * (g + 2)) ≤ G' g := by
  have hself : ∀ b, b ≤ G b := fun b =>
    (Nat.le_self_pow (by omega) (b + 2)).trans' (by omega) |>.trans (hG.1.2 b)
  have hiterImpl : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih => exact fun b => (hself b).trans (by rw [Function.iterate_succ_apply]; exact ih _)
  have hpowImpl : g + g * (g * (g + 2)) ≤ (g + 2) ^ (g + 2) := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp
    · calc g + g * (g * (g + 2)) ≤ (g + 2) ^ 3 := by nlinarith
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc g + g * (g * (g + 2)) ≤ G g := hpowImpl.trans (hG.1.2 g)
    _ ≤ G^[98] (G g) := hiterImpl 98 _
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hG.2 g

theorem liftCondition_162 : LiftCondition_20 := by
  classical
  intro _ hpowImpl G G' hG _ ι _ _ 𝒟 g hMinpolyIdentity_4 p _ K _ _ A hA
  obtain ⟨r, hr, hexpImpl, hmem⟩ := sNeFractionalIdeal hpowImpl 𝒟 hMinpolyIdentity_4 hA Finset.univ
  refine ⟨r, fun l => (degreeOf_lt_iff (hMinpolyIdentity_4.pos l)).2 fun a ha =>
    (hexpImpl a ha l).1 (Finset.mem_univ _), ?_⟩
  rw [leadEqMvPolynomial]
  refine submoduleDepBound_2 ?_ hmem
  have hcard : (Finset.univ : Finset {l // l ∉ 𝒟.T}).card ≤ g :=
    (Fintype.card_subtype_le _).trans hMinpolyIdentity_4.card_le
  have := (Nat.add_le_add_left (Nat.mul_le_mul_right (g * (g + 2)) hcard) g).trans (leAddRightLeSelfPowLe hG g)
  exact_mod_cast this

end Arithmetic.CurveReduction.EffectiveFormImpl
