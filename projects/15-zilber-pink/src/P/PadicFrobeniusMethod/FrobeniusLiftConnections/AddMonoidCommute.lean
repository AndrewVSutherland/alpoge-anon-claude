import P.PadicFrobeniusMethod.FrobeniusLiftConnections.CofiniteProdMkProd

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusLifts
open Filter PowerSeries Matrix
variable {R R' A A' W n : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing A'] [AddCommGroup W] [Fintype n]
  [DecidableEq n] {m m' : ℕ}
attribute [local instance 10000] Ring.toIntAlgebra AddCommGroup.toIntModule

def matrixNeNatAbs (I : Fin m → ℕ) : List (Fin m) := (List.finRange m).flatMap fun i => List.replicate (I i) i
theorem countIdentity_6 (I : Fin m → ℕ) (j : Fin m) : (matrixNeNatAbs I).count j = I j := by
  rw [matrixNeNatAbs, List.count_flatMap, ← Fin.sum_univ_def]; simp [List.count_replicate]
def finrankEqSubmodule (D : Fin m → AddMonoid.End W) (I : Fin m → ℕ) : AddMonoid.End W := ((matrixNeNatAbs I).map D).prod
variable {D : Fin m → AddMonoid.End W}
theorem oneIdentity_29 : finrankEqSubmodule D 0 = 1 := by
  rw [finrankEqSubmodule, show matrixNeNatAbs 0 = [] from List.flatMap_eq_nil_iff.2 fun _ _ => rfl]; rfl
theorem singleEqMul (h : ∀ i j, Commute (D i) (D j)) (I : Fin m → ℕ) (j : Fin m) : finrankEqSubmodule D (I + Pi.single j 1) = finrankEqSubmodule D I * D j := by
  rw [finrankEqSubmodule, ((List.perm_iff_count (l₂ := matrixNeNatAbs I ++ [j])).2 fun i => by
    by_cases e : j = i <;> simp [countIdentity_6, e, List.count_singleton]).map D |>.prod_eq'
      (List.pairwise_map.2 (List.pairwise_of_forall h))]
  simp [finrankEqSubmodule]
namespace filterInProof
variable (F : filterInProof A) {F' : filterInProof A'} (u : Fin m → A) (l : W →+ A) {δ : KillKillData A}
variable (D) in
def T : W →+ A where
  toFun w := F.S u fun I => l (finrankEqSubmodule D I w)
  map_zero' := by simp only [map_zero]; exact map_zero _
  map_add' v w := by simp only [map_add]; exact map_add (F.S u) _ _
def subalgebraInProof_5 (δ : KillKillData A) : Prop := δ F.π = 0 ∧ ∀ k, ∀ z ∈ F.J k, δ z ∈ F.J k
theorem comapInProof : F.psImpl.subalgebraInProof_5 diagonalEqSubmoduleZMod := ⟨derivativeIdentity _, F.coeffDerivativeIdealMem⟩
theorem constantCoeffMembership_2 (a : A) : (C a, a) ∈ grImpl constantCoeff := constantCoeff_C a
theorem evalIdentity_26 {z w : A⟦X⟧ × A} (h : z ∈ F.ev) (k : w ∈ F.ev) (e : z.1 - w.1 = 0) : z.2 = w.2 :=
  sub_eq_zero.1 (F.evalIffAeval_2 (e ▸ (sub_mem h k : (z.1 - w.1, z.2 - w.2) ∈ _)))
theorem minIdentity (w : W) : F.T D 0 l w = l w := (F.monoIdealOneMulEq _).trans (by rw [oneIdentity_29]; rfl)
variable {F u l}
theorem commuteSubalgebraMem {Γ : Subring (A × A')} (c : F.submoduleResidueField F' Γ) {u' l'} (hu : ∀ i, (u i, u' i) ∈ Γ) (hl : ∀ w, (l w, l' w) ∈ Γ) (w : W) :
    (F.T D u l w, F'.T D u' l' w) ∈ Γ := c.S hu fun _ => hl _
theorem sumIdentity_798 (h : ∀ i j, Commute (D i) (D j)) (r : F.subalgebraInProof_5 δ) {α : Fin m → A} {ι : Type} [Fintype ι] {β : ι → A} {l' : ι → W →+ A}
    (e : ∀ w, δ (l w) = ∑ j, α j * l (D j w) - ∑ c, β c * l' c w) (w : W) :
    δ (F.T D u l w) = ∑ j, (α j + F.π * δ (u j)) * F.T D u l (D j w) - ∑ c, β c * F.T D u (l' c) w := by
  have c : ∀ I j, D j (finrankEqSubmodule D I w) = finrankEqSubmodule D I (D j w) := fun I j => DFunLike.congr_fun
    (Commute.list_prod_right _ _ (List.forall_mem_map.2 fun i _ => h j i)).eq w
  refine (F.singleIdentity_106 u _ δ r.1 r.2).trans ?_
  rw [show (fun I => δ (l (finrankEqSubmodule D I w))) = ∑ j, α j • (fun I => l (finrankEqSubmodule D I (D j w))) - ∑ c, β c • fun I => l' c (finrankEqSubmodule D I w) by
    ext I; simp [e, c]]
  simp only [map_sub, map_sum, map_smul, singleEqMul h, add_mul, Finset.sum_add_distrib, smul_eq_mul]
  exact (sub_add_eq_add_sub _ _ _).trans rfl
def mvPolynomialPolynomial_3 (u : Fin m → A) (i : Fin m) : A⟦X⟧ := C (u i) * X
theorem constantCoeffMembership (i : Fin m) : (mvPolynomialPolynomial_3 u i, (0 : Fin m → A) i) ∈ grImpl constantCoeff := show constantCoeff (C (u i) * X) = 0 by simp
theorem singleInProof_4 (i : Fin m) : (mvPolynomialPolynomial_3 u i, u i) ∈ F.ev := by simpa [mvPolynomialPolynomial_3] using mul_mem (F.powerSeriesEqAeval (u i)) F.depEqCoeff
theorem leibnizDerivativeIdentityEq (i : Fin m) : diagonalEqSubmoduleZMod (mvPolynomialPolynomial_3 u i) = C (u i) := by rw [mvPolynomialPolynomial_3, diagonalEqSubmoduleZMod.leibniz, derivativeIdentity, oneIdentity_160]; simp
variable (F u l) in
theorem intermediateFieldIdentity (h : ∀ i j, Commute (D i) (D j)) : ∃ L : W →+ A⟦X⟧, ∀ w, constantCoeff (L w) = l w ∧ (L w, F.T D u l w) ∈ F.ev ∧
    diagonalEqSubmoduleZMod (L w) = ∑ j, C (F.π * u j) * L (D j w) := ⟨F.psImpl.T D (mvPolynomialPolynomial_3 u) (C.toAddMonoidHom.comp l), fun w =>
  ⟨Eq.trans (commuteSubalgebraMem F.existsZModIsOfFinAddOrder constantCoeffMembership (l := C.toAddMonoidHom.comp l) (l' := l) (fun _ => constantCoeffMembership_2 _) w) (F.minIdentity l w), commuteSubalgebraMem F.existsNumberFieldSubalgebra singleInProof_4 (fun _ => F.powerSeriesEqAeval _) w,
    (sumIdentity_798 h F.comapInProof (α := 0) (β := Empty.elim) (l' := Empty.elim) (fun _ => (derivativeIdentity _).trans (by simp)) w).trans (by
      simp only [leibnizDerivativeIdentityEq, map_mul, Pi.zero_apply, zero_add, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]; rfl)⟩⟩
end filterInProof

structure addSubgroupLam (R n : Type) [CommRing R] [Fintype n] (m : ℕ) where
  d : Fin m → KillKillData R
  B : Fin m → Matrix n n R
  mvPolynomialNeAeval : ∀ i j f, d i (d j f) = d j (d i f)
  evalEqZero_7 : ∀ i j, (B j).map (d i) + B j * B i = (B i).map (d j) + B i * B j
namespace addSubgroupLam
open filterInProof
variable (a : addSubgroupLam R n m) (F : filterInProof A) {F' : filterInProof A'} (x : R →+* A) (u : Fin m → A) {δ : KillKillData A}
def existsFderivContDiff (i : Fin m) : AddMonoid.End R := (a.d i).toLinearMap.toAddMonoidHom
@[simp] theorem addMonoidEndEq (i : Fin m) (f : R) : a.existsFderivContDiff i f = a.d i f := rfl
def subgroupEquivEval (i : Fin m) : AddMonoid.End (n → R) := AddMonoidHom.mk' (fun v => a.d i ∘ v + v ᵥ* a.B i) fun v w => by
  ext; simp only [add_vecMul, Pi.add_apply, Function.comp_apply, map_add]; ring
theorem addIdentity_414 (i : Fin m) (v : n → R) : a.subgroupEquivEval i v = a.d i ∘ v + v ᵥ* a.B i := rfl
theorem mulEqSubring (i j : Fin m) : Commute (a.existsFderivContDiff i) (a.existsFderivContDiff j) := AddMonoidHom.ext (a.mvPolynomialNeAeval i j)
theorem mulEqAdd_6 {k : Type} (δ : KillKillData A) (M : Matrix k n A) (N : Matrix n n A) : (M * N).map δ = M.map δ * N + M * N.map δ := by
  ext i j; simp [mul_apply, Finset.sum_add_distrib, add_comm, mul_comm]
theorem commuteInProof (i j : Fin m) : Commute (a.subgroupEquivEval i) (a.subgroupEquivEval j) := AddMonoidHom.ext fun v => funext fun c => by
  have e := fun i j => congrFun (congrFun (mulEqAdd_6 (a.d i) (of fun _ : Unit => v) (a.B j)) ()) c
  have := congrFun (congrArg (v ᵥ* ·) (a.evalEqZero_7 i j)) c
  change ∀ i j, a.d i ((v ᵥ* a.B j) c) = (a.d i ∘ v ᵥ* a.B j) c + (v ᵥ* (a.B j).map (a.d i)) c at e
  change a.d i (a.d j (v c) + _) + ((a.d j ∘ v + v ᵥ* a.B j) ᵥ* a.B i) c = a.d j (a.d i (v c) + _) + ((a.d i ∘ v + v ᵥ* a.B i) ᵥ* a.B j) c
  simp only [map_add, e, add_vecMul, vecMul_add, vecMul_vecMul, Pi.add_apply, a.mvPolynomialNeAeval i j] at this ⊢
  linear_combination this
theorem mulIdentity_1267 [Module R W] (h : ∀ i j, Commute (D i) (D j)) (z : ∀ i (f : R) w, D i (f • w) = a.d i f • w + f • D i w)
    {l : W →+ A} (e : ∀ (f : R) w, l (f • w) = x f * l w) (f : R) (w : W) :
    F.T D u l (f • w) = F.T a.existsFderivContDiff u x f * F.T D u l w := by
  obtain ⟨L, hL⟩ := F.intermediateFieldIdentity u l h
  obtain ⟨K, hK⟩ := F.intermediateFieldIdentity u x a.mulEqSubring
  refine F.evalIdentity_26 (hL _).2.1 (mul_mem (hK f).2.1 (hL w).2.1)
    (F.aevalIff (g := fun p : R × W => L (p.1 • p.2) - K p.1 * L p.2) (fun p => ?_) (fun I t p => ?_) (f, w))
  · rw [map_sub, map_mul, (hL _).1, (hL _).1, (hK _).1, e]; exact sub_self _
  · convert sum_mem fun j (_ : j ∈ Finset.univ) => I.mul_mem_left (C (F.π * u j)) (add_mem (t (a.existsFderivContDiff j p.1, p.2)) (t (p.1, D j p.2)))
    rw [map_sub, diagonalEqSubmoduleZMod.leibniz, (hL _).2.2, (hL _).2.2, (hK _).2.2, smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [z, map_add, addMonoidEndEq]; ring
theorem xLeSubring_3 {f : R} {s : Finset (Fin m)} (h : ∀ i, a.d i f = if i ∈ s then 1 else 0) :
    F.T a.existsFderivContDiff u x f = x f + ∑ i ∈ s, F.π * u i := by
  obtain ⟨K, hK⟩ := F.intermediateFieldIdentity u x a.mulEqSubring
  have k : ∀ (f : R) (c : A), diagonalEqSubmoduleZMod (K f) = C c → K f - (C (x f) + C c * X) = 0 := fun f c e => F.aevalIff (g := fun _ : Unit => _)
    (fun _ => by simp [(hK f).1]) (fun I _ _ => by
      rw [map_sub, map_add, e, diagonalEqSubmoduleZMod.leibniz, derivativeIdentity, derivativeIdentity, oneIdentity_160]; simp) ()
  have o := k 1 0 (by simp [(hK _).2.2])
  rw [map_zero, zero_mul, add_zero, map_one x, map_one C, sub_eq_zero] at o
  exact (F.evalIdentity_26 (hK f).2.1 (add_mem (F.powerSeriesEqAeval _) (mul_mem (F.powerSeriesEqAeval _) F.depEqCoeff)) (k f (∑ i ∈ s, F.π * u i)
    (by simp [(hK _).2.2, h, apply_ite K, o]))).trans (congrArg (x f + ·) (mul_one _))
def idealSpan_4 : R →+* A where
  __ := F.T a.existsFderivContDiff u x
  map_one' := (a.xLeSubring_3 F x u (s := ∅) fun i => (a.d i).map_one_eq_zero).trans (by simp)
  map_mul' := a.mulIdentity_1267 F x u a.mulEqSubring (fun i f w => ((a.d i).leibniz f w).trans ((add_comm _ _).trans (congrArg (· + _)
    (mul_comm _ _)))) (map_mul x)
def la (b : n) : (n → R) →+ A := (x : R →+ A).comp (Pi.evalAddMonoidHom _ b)
def Y : Matrix n n A := of fun c b => F.T a.subgroupEquivEval u (la x b) (Pi.single c 1)
theorem idealSpanEqAdd {t : Fin m → R} (h : ∀ i j, a.d i (t j) = if i = j then 1 else 0) (j : Fin m) :
    a.idealSpan_4 F x u (t j) = x (t j) + F.π * u j := (a.xLeSubring_3 F x u (s := {j}) fun i => by simp [h]).trans (by simp)
theorem idealSpanEqX_2 : a.idealSpan_4 F x 0 = x := RingHom.ext (F.minIdentity _)
theorem oneIdentity_7 : a.Y F x 0 = 1 := Matrix.ext fun c b => (F.minIdentity _ _).trans (by
  by_cases e : c = b <;> simp [la, e, one_apply])
theorem idealSpanIdentity_42 (v : n → R) (b : n) : F.T a.subgroupEquivEval u (la x b) v = (a.idealSpan_4 F x u ∘ v ᵥ* a.Y F x u) b := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  refine Finset.sum_congr rfl fun c _ => a.mulIdentity_1267 F x u a.commuteInProof (fun i f w => funext fun c => ?_) (fun f w => map_mul x _ _) _ _
  simp [addIdentity_414, smul_vecMul, mul_add, mul_comm, add_assoc, add_left_comm]
variable {F x u}
theorem idealSpanMembership_2 {Γ : Subring (A × A')} (c : F.submoduleResidueField F' Γ) {u'} {x' : R →+* A'} (hu : ∀ i, (u i, u' i) ∈ Γ) (hx : ∀ f, (x f, x' f) ∈ Γ) :
    (∀ f, (a.idealSpan_4 F x u f, a.idealSpan_4 F' x' u' f) ∈ Γ) ∧ ∀ i j, (a.Y F x u i j, a.Y F' x' u' i j) ∈ Γ :=
  ⟨commuteSubalgebraMem c hu hx, fun _ _ => commuteSubalgebraMem c hu (fun _ => hx _) _⟩
theorem idealSpan_5 (f : A →+* A') (c : F.submoduleResidueField F' (grImpl f)) :
    f.comp (a.idealSpan_4 F x u) = a.idealSpan_4 F' (f.comp x) (f ∘ u) ∧ (a.Y F x u).map f = a.Y F' (f.comp x) (f ∘ u) :=
  (a.idealSpanMembership_2 c (x' := f.comp x) (u' := f ∘ u) (fun _ => rfl) fun _ => rfl).imp (fun h => RingHom.ext h) fun h => Matrix.ext h
theorem idealSpanIdentity_14 (r : F.subalgebraInProof_5 δ) {α : Fin m → A} (e : ∀ f, δ (x f) = ∑ j, α j * x (a.d j f)) :
    (∀ f, δ (a.idealSpan_4 F x u f) = ∑ j, (α j + F.π * δ (u j)) * a.idealSpan_4 F x u (a.d j f)) ∧ (a.Y F x u).map δ =
      (∑ j, (α j + F.π * δ (u j)) • (a.B j).map (a.idealSpan_4 F x u)) * a.Y F x u - a.Y F x u * ∑ j, α j • (a.B j).map x := by
  refine ⟨fun f => (sumIdentity_798 a.mulEqSubring r (β := Empty.elim) (l' := Empty.elim) (fun f => (e f).trans (by simp)) f).trans
    (sub_zero _), Matrix.ext fun c b => (sumIdentity_798 a.commuteInProof r (α := α) (β := fun c => (∑ j, α j • (a.B j).map x) c b) (l' := la x)
      (fun v => (e _).trans ?_) _).trans (congrArg₂ _ ?_ (Finset.sum_congr rfl fun _ _ => mul_comm _ _))⟩
  · simp only [Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    simp [la, addIdentity_414, vecMul, dotProduct, mul_add, Finset.mul_sum, mul_comm, mul_left_comm]
  · rw [Finset.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, idealSpanIdentity_42, show a.subgroupEquivEval j (Pi.single c 1) = a.B j c by ext i; by_cases e : i = c <;> simp [addIdentity_414, e]]; rfl
theorem mulMembership_42 {Γ : Subring (A × A')} {M N : Matrix n n A} {M' N' : Matrix n n A'} (h : ∀ i j, (M i j, M' i j) ∈ Γ)
    (k : ∀ i j, (N i j, N' i j) ∈ Γ) (i j : n) : ((M * N) i j, (M' * N') i j) ∈ Γ := by
  rw [mul_apply, mul_apply, prod_mk_sum]; exact sum_mem fun c _ => mul_mem (h i c) (k c j)
theorem gen (b : addSubgroupLam R' n m') (η : R' →+* R) (t : Fin m' → R) (h : ∀ i f, a.d i (η f) = ∑ k, a.d i (t k) * η (b.d k f))
    {Γ : Matrix n n R} (fl : ∀ i, Γ.map (a.d i) + Γ * a.B i = (∑ k, a.d i (t k) • (b.B k).map η) * Γ)
    {y : R' →+* A} {u₀ v : Fin m' → A} (e : b.idealSpan_4 F y u₀ = x.comp η) (hvImpl : ∀ k, a.idealSpan_4 F x u (t k) = x (t k) + F.π * v k)
    {M N : Matrix n n A} (s : b.Y F y u₀ * M = Γ.map x * N) : b.idealSpan_4 F y (u₀ + v) = (a.idealSpan_4 F x u).comp η ∧
      b.Y F y (u₀ + v) * M = Γ.map (a.idealSpan_4 F x u) * (a.Y F x u * N) := by
  obtain ⟨ρ, r1, r2⟩ := F.matrixZMod (m := m)
  have tendstoGtAtTop : ρ 0 = 0 := F.reg _ ((r2 0).symm.trans (if_pos rfl))
  obtain ⟨V, hV⟩ : ∃ V : Fin m' → A⟦X⟧, ∀ k, F.psImpl.matrixInProof_121 (ringHomGt_2 r1) (mvPolynomialPolynomial_3 u) (fun I => C (x (finrankEqSubmodule a.existsFderivContDiff I (t k)))) = V k := ⟨_, fun _ => rfl⟩
  have mvPolynomialBound : F.submoduleResidueField F.psImpl (grImpl C) := subEqZeroElim _ (fun k z n => by
    rw [psImpl, RingHom.mem_ker, map_C, Ideal.Quotient.eq_zero_iff_mem.2 n, map_zero]) rfl
  have valueEqZero_27 : ∀ k, (C (u₀ k) + V k, u₀ k) ∈ grImpl constantCoeff := fun k => by
    have := F.existsZModIsOfFinAddOrder.matrixInProof_121 (ringHomGt_2 r1) r1 (fun _ => constantCoeffMembership_2 _) (constantCoeffMembership (u := u)) fun I => constantCoeffMembership_2 (x (finrankEqSubmodule a.existsFderivContDiff I (t k)))
    rw [hV, matrixEqMul_53, tendstoGtAtTop, zero_mul] at this
    simpa using add_mem (constantCoeffMembership_2 (u₀ k)) this
  have Vleft : ∀ k, (C (u₀ k) + V k, (u₀ + v) k) ∈ F.ev := fun k => add_mem (F.powerSeriesEqAeval _) (show (_, _) ∈ _ by
    convert F.existsNumberFieldSubalgebra.matrixInProof_121 (ringHomGt_2 r1) r1 (fun _ => F.powerSeriesEqAeval _) (singleInProof_4 (u := u)) fun I => F.powerSeriesEqAeval (x (finrankEqSubmodule a.existsFderivContDiff I (t k)))
    · exact (hV k).symm
    · refine sub_eq_zero.1 (F.reg _ ((mul_sub _ _ _).trans (sub_eq_zero.2 (add_left_cancel ((hvImpl k).symm.trans
        ((F.matrixIdentity_495 r1 u _ r2).trans ?_))))))
      rw [oneIdentity_29]; rfl)
  obtain ⟨a1, a2⟩ := a.idealSpanIdentity_14 (u := mvPolynomialPolynomial_3 u) (x := C.comp x) F.comapInProof (α := 0) fun f => (derivativeIdentity _).trans (by simp)
  obtain ⟨b1Impl, b2Impl⟩ := b.idealSpanIdentity_14 (u := fun k => C (u₀ k) + V k) (x := C.comp y) F.comapInProof (α := 0) fun f => (derivativeIdentity _).trans (by simp)
  obtain ⟨a3, a4Impl⟩ := a.idealSpanMembership_2 F.existsZModIsOfFinAddOrder (x := C.comp x) (x' := x) (constantCoeffMembership (u := u)) fun _ => constantCoeffMembership_2 _
  obtain ⟨b3Impl, b4Impl⟩ := b.idealSpanMembership_2 F.existsZModIsOfFinAddOrder (x := C.comp y) (x' := y) valueEqZero_27 fun _ => constantCoeffMembership_2 _
  obtain ⟨ackBound_2, ackBound_3⟩ := a.idealSpanMembership_2 F.existsNumberFieldSubalgebra (x := C.comp x) (x' := x) (singleInProof_4 (u := u)) fun _ => F.powerSeriesEqAeval _
  obtain ⟨pointSubmoduleLePow, phiInProof⟩ := b.idealSpanMembership_2 F.existsNumberFieldSubalgebra (x := C.comp y) (x' := y) Vleft fun _ => F.powerSeriesEqAeval _
  have Vright : ∀ k, diagonalEqSubmoduleZMod (a.idealSpan_4 F.psImpl (C.comp x) (mvPolynomialPolynomial_3 u) (t k)) = F.psImpl.π * diagonalEqSubmoduleZMod (C (u₀ k) + V k) := fun k => by
    rw [show a.idealSpan_4 F.psImpl (C.comp x) (mvPolynomialPolynomial_3 u) (t k) = C _ + C F.π * V k from hV k ▸ F.psImpl.matrixIdentity_495 (ringHomGt_2 r1) _ _ fun I => by
      rw [show F.psImpl.co I = C (F.co I) from ((map_prod C _ _).trans (Finset.prod_congr rfl fun _ _ => mvPolynomialBound.dp _)).symm,
        ← map_zero C, ← apply_ite C, r2, map_mul]; rfl, map_add, map_add, diagonalEqSubmoduleZMod.leibniz, derivativeIdentity, derivativeIdentity, derivativeIdentity, smul_zero, add_zero,
      zero_add, zero_add]; rfl
  rw [idealSpanEqX_2] at a3
  rw [oneIdentity_7] at a4Impl
  rw [e] at b3Impl
  simp only [Pi.zero_apply, zero_add, zero_smul, Finset.sum_const_zero, mul_zero, sub_zero, ← Vright] at a1 a2 b1Impl b2Impl
  generalize a.idealSpan_4 F.psImpl (C.comp x) (mvPolynomialPolynomial_3 u) = τ at *
  generalize b.idealSpan_4 F.psImpl (C.comp y) _ = τ' at *
  obtain rfl : τ' = τ.comp η := RingHom.ext fun f => sub_eq_zero.1 (F.aevalIff (g := fun f => τ' f - τ (η f))
    (fun f => (map_sub _ _ _).trans (sub_eq_zero.2 ((b3Impl f).trans (a3 _).symm))) (fun I s f => by
      convert sum_mem fun k (_ : k ∈ Finset.univ) => I.mul_mem_left (diagonalEqSubmoduleZMod (τ (t k))) (s (b.d k f))
      simp only [map_sub, b1Impl, mul_sub, Finset.sum_sub_distrib, a1, h, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm (f := fun j k => _ * (_ * (_ * τ (η (b.d k f)))))]) f)
  refine ⟨RingHom.ext fun f => F.evalIdentity_26 (pointSubmoduleLePow f) (ackBound_2 (η f)) (sub_self _), ?_⟩
  generalize a.Y F.psImpl (C.comp x) (mvPolynomialPolynomial_3 u) = P at *
  generalize b.Y F.psImpl (C.comp y) _ = Q at *
  have c0 : ∀ M : Matrix n n A, (M.map C).map diagonalEqSubmoduleZMod = 0 := fun M => Matrix.ext fun _ _ => derivativeIdentity _
  have g : (Γ.map τ).map diagonalEqSubmoduleZMod + Γ.map τ * ∑ j, (F.psImpl.π * diagonalEqSubmoduleZMod (mvPolynomialPolynomial_3 u j)) • (a.B j).map τ =
      (∑ k, diagonalEqSubmoduleZMod (τ (t k)) • (b.B k).map (τ.comp η)) * Γ.map τ := by
    rw [show (Γ.map τ).map diagonalEqSubmoduleZMod = ∑ j, (F.psImpl.π * diagonalEqSubmoduleZMod (mvPolynomialPolynomial_3 u j)) • (Γ.map (a.d j)).map τ by
      ext i j : 2; simp [a1, Matrix.sum_apply], Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [mul_smul_comm, ← smul_add, ← Matrix.map_mul, ← Matrix.map_add _ (map_add τ), fl, a1, Finset.sum_smul]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.map_mul, ← smul_mul_assoc]
    congr 1; ext i j : 2; simp [Matrix.sum_apply, Finset.mul_sum, mul_assoc]
  have z : (Q * M.map C - Γ.map τ * (P * N.map C)).map diagonalEqSubmoduleZMod =
      (∑ k, diagonalEqSubmoduleZMod (τ (t k)) • (b.B k).map (τ.comp η)) * (Q * M.map C - Γ.map τ * (P * N.map C)) := by
    rw [Matrix.map_sub _ (map_sub (diagonalEqSubmoduleZMod (A := A))), mulEqAdd_6, mulEqAdd_6, mulEqAdd_6, c0, c0, a2, b2Impl, mul_sub, ← mul_assoc _ (Γ.map τ), ← g]
    simp only [mul_zero, add_zero, add_mul, mul_assoc]
  refine Matrix.ext fun i j => F.evalIdentity_26 (mulMembership_42 phiInProof (N := M.map C) (fun _ _ => F.powerSeriesEqAeval _) i j) (mulMembership_42 (M := Γ.map τ)
    (fun _ _ => ackBound_2 _) (mulMembership_42 ackBound_3 (N := N.map C) fun _ _ => F.powerSeriesEqAeval _) i j)
      (F.aevalIff (g := fun i => (Q * M.map C - Γ.map τ * (P * N.map C)) i j) (fun i => ?_) (fun I s i => ?_) i)
  · refine Eq.trans (sub_mem (mulMembership_42 b4Impl (N := M.map C) (N' := M) (fun _ _ => constantCoeffMembership_2 _) i j) (mulMembership_42 (M := Γ.map τ)
      (M' := Γ.map x) (fun _ _ => a3 _) (mulMembership_42 a4Impl (N := N.map C) (N' := N) fun _ _ => constantCoeffMembership_2 _) i j)) ?_
    rw [s, one_mul]; exact sub_self _
  · exact (congrArg (· ∈ I) (congrFun (congrFun z i) j)).mpr (sum_mem fun c _ => I.mul_mem_left _ (s c))
theorem castGtDistinct {t : Fin m → R} (h : ∀ i j, a.d i (t j) = if i = j then 1 else 0) (v : Fin m → A) :
    a.idealSpan_4 F x (u + v) = a.idealSpan_4 F (a.idealSpan_4 F x u) v ∧ a.Y F x (u + v) = a.Y F (a.idealSpan_4 F x u) v * a.Y F x u := by
  simpa using a.gen a (.id R) t (by simp [h]) (Γ := 1) (fun i => by
    rw [show (1 : Matrix n n R).map (a.d i) = 0 by ext c e; by_cases l : c = e <;> simp [l]]; simp [h]) rfl
    (a.idealSpanEqAdd F _ v h) (M := 1) (N := a.Y F x u) (by simp)
theorem contDiffAtEqFderiv_2 (b : addSubgroupLam R' n m') (η : R' →+* R) (t : Fin m' → R) (h : ∀ i f, a.d i (η f) = ∑ k, a.d i (t k) * η (b.d k f))
    {Γ : Matrix n n R} (fl : ∀ i, Γ.map (a.d i) + Γ * a.B i = (∑ k, a.d i (t k) • (b.B k).map η) * Γ) {v : Fin m' → A}
    (hvImpl : ∀ k, a.idealSpan_4 F x u (t k) = x (t k) + F.π * v k) : b.idealSpan_4 F (x.comp η) v = (a.idealSpan_4 F x u).comp η ∧
      b.Y F (x.comp η) v * Γ.map x = Γ.map (a.idealSpan_4 F x u) * a.Y F x u := by
  simpa only [zero_add, mul_one] using a.gen b η t h fl (b.idealSpanEqX_2 F _) hvImpl (M := Γ.map x) (N := 1) (by simp [oneIdentity_7])
end addSubgroupLam

end PureShimura.FrobeniusLifts
