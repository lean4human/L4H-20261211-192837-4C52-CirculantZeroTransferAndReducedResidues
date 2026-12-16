import Target
open Polynomial Finset
open scoped Classical

lemma slCycl {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : IsPrimitiveRoot z d)
    (p : ℚ[X]) : cyclotomic d ℚ ∣ p ↔ aeval z p = 0 := by
  rw [cyclotomic_eq_minpoly_rat hz hd, minpoly.dvd_iff]

lemma slMom {ι : Type} [Fintype ι] (f w : ι → ℂ)
    (h : ∀ k : ℕ, ∑ i, f i ^ k * w i = 0) (s : Finset ℂ) (k : ℕ) :
    ∑ i, f i ^ k * w i * ∏ z ∈ s, (f i - z) = 0 := by
  induction s using Finset.induction_on generalizing k with
  | empty => simpa using h k
  | @insert z s hz ih =>
    simp only [prod_insert hz]
    have ht := congrArg₂ (fun a b : ℂ => a - z*b) (ih (k+1)) (ih k)
    simp only [mul_zero,sub_zero] at ht
    refine Eq.trans ?_ ht
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring

lemma slSep {ι : Type} [Fintype ι] (f w : ι → ℂ) :
    (∀ k : ℕ, ∑ i, f i ^ k * w i = 0) ↔
      ∀ j, ∑ i, (if f i = f j then w i else 0) = 0 := by
  constructor
  · intro h j
    let s := (univ.image f).erase (f j)
    have hn : (∏ z ∈ s, (f j - z)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun z hz => sub_ne_zero.mpr (mem_erase.mp hz).1.symm
    apply (mul_eq_zero.mp _).resolve_right hn
    refine Eq.trans ?_ (slMom f w h s 0)
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    by_cases he : f i = f j
    · simp [he]
    · have hi : f i ∈ s := mem_erase.mpr ⟨he,mem_image_of_mem _ (mem_univ i)⟩
      rw [prod_eq_zero hi (sub_self _)]
      simp [he]
  · intro h k
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image f) (g := f)
      (fun i hi => mem_image_of_mem f hi)]
    apply sum_eq_zero
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    rw [← mul_zero (f j ^ k), ← h j, mul_sum, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases he : f i = f j <;> simp [he]


variable {n : ℕ} [NeZero n] {ζ : ℂ}

noncomputable def slχ (ζ : ℂ) (a : ZMod n) := ζ ^ a.val

lemma slMod (h : IsPrimitiveRoot ζ n) (k : ℕ) : ζ ^ (k % n) = ζ ^ k := by
  calc
    _ = ζ ^ (k%n + n*(k/n)) := by rw [pow_add,pow_mul,h.pow_eq_one,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

lemma slAdd (h : IsPrimitiveRoot ζ n) (a b : ZMod n) :
    slχ ζ (a+b) = slχ ζ a * slχ ζ b := by
  unfold slχ
  rw [ZMod.val_add, ← pow_add]
  exact slMod h _

lemma slMul (h : IsPrimitiveRoot ζ n) (a b : ZMod n) :
    slχ ζ (a*b) = (slχ ζ a) ^ b.val := by
  unfold slχ
  rw [ZMod.val_mul, ← pow_mul]
  exact slMod h _

lemma slOrth (h : IsPrimitiveRoot ζ n) (a : ZMod n) :
    ∑ j : ZMod n, slχ ζ (a*j) = if a = 0 then (n : ℂ) else 0 := by
  split_ifs with ha
  · simp [ha, slχ, ZMod.card]
  have hn : slχ ζ a ≠ 1 := by
    intro he
    have hd := (h.pow_eq_one_iff_dvd a.val).mp he
    exact ha ((ZMod.val_eq_zero a).mp (Nat.eq_zero_of_dvd_of_lt hd a.val_lt))
  have he : slχ ζ a * ∑ j : ZMod n, slχ ζ (a*j) = ∑ j : ZMod n, slχ ζ (a*j) := by
    rw [mul_sum]
    apply sum_bijective (fun j => 1+j) (Equiv.addLeft 1).bijective (by simp)
    intro j _
    rw [mul_add,mul_one,slAdd h]
  exact (mul_eq_zero.mp (show (slχ ζ a - 1) * (∑ j : ZMod n, slχ ζ (a*j)) = 0 by
    rw [sub_mul,one_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr hn)


noncomputable def slH (C : Finset (ZMod n)) : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun a b =>
    if b - a ∈ C then Complex.I else if a - b ∈ C then -Complex.I else 0

noncomputable def slF (C : Finset (ZMod n)) (j : ZMod n) : ℚ[X] :=
  C.sum fun c => X ^ (j*c).val - X ^ (-(j*c)).val

noncomputable def slL (ζ : ℂ) (C : Finset (ZMod n)) (j : ZMod n) :=
  Complex.I * aeval ζ (slF C j)

lemma slRow (C : Finset (ZMod n)) (hc : ∀ c ∈ C, -c ∉ C)
    (v : ZMod n) (w : ZMod n → ℂ) :
    ∑ x, slH C v x * w x =
      ∑ c ∈ C, Complex.I * (w (v+c) - w (v-c)) := by
  have hh (x : ZMod n) : slH C v x * w x =
      (if x-v ∈ C then Complex.I * w x else 0) -
      (if v-x ∈ C then Complex.I * w x else 0) := by
    by_cases he : x-v ∈ C
    · have hn : v-x ∉ C := by simpa using hc _ he
      simp [slH,he,hn]
    · by_cases hn : v-x ∈ C <;> simp [slH,he,hn]
  simp_rw [hh,mul_sub]
  rw [sum_sub_distrib,sum_sub_distrib,← sum_filter,← sum_filter]
  congr 1
  · symm
    apply sum_bijective (fun c => v+c) (Equiv.addLeft v).bijective (by simp)
    intros; rfl
  · symm
    apply sum_bijective (fun c => v-c) (Function.Involutive.bijective
      (show Function.Involutive (fun c => v-c) by intro c; exact sub_sub_cancel v c)) (by simp)
    intros; rfl

lemma slEigen (h : IsPrimitiveRoot ζ n) (C : Finset (ZMod n)) (hc : ∀ c ∈ C, -c ∉ C)
    (v j : ZMod n) :
    ∑ x, slH C v x * slχ ζ (x*j) = slL ζ C j * slχ ζ (v*j) := by
  rw [slRow C hc v (fun x => slχ ζ (x*j))]
  unfold slL slF
  rw [map_sum, mul_sum,sum_mul]
  apply sum_congr rfl
  intro c _
  rw [map_sub,map_pow,map_pow,aeval_X,add_mul,sub_eq_add_neg v c,add_mul,
    neg_mul,mul_comm c j,slAdd h,slAdd h]
  unfold slχ
  ring

lemma slPowers (h : IsPrimitiveRoot ζ n) (C : Finset (ZMod n)) (hc : ∀ c ∈ C, -c ∉ C)
    (k : ℕ) (v : ZMod n) :
    (slH C ^ k) v 0 * (n : ℂ) = ∑ j, slL ζ C j ^ k * slχ ζ (v*j) := by
  induction k generalizing v with
  | zero =>
    simp only [pow_zero,Matrix.one_apply,one_mul,slOrth h]
    split <;> simp
  | succ k ih =>
    rw [pow_succ',Matrix.mul_apply,sum_mul]
    simp_rw [mul_assoc,ih,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [pow_succ,mul_assoc,← slEigen h C hc v j,mul_sum]
    apply sum_congr rfl
    intro x _
    ring

noncomputable def slP (C : Finset (ZMod n)) (j : ZMod n) : ℚ[X] :=
  ∑ i : ZMod n, if cyclotomic n ℚ ∣ slF C i - slF C j then X ^ i.val else 0

lemma slEq (h : IsPrimitiveRoot ζ n) (C : Finset (ZMod n)) (i j : ZMod n) :
    cyclotomic n ℚ ∣ slF C i - slF C j ↔ slL ζ C i = slL ζ C j := by
  rw [slCycl (NeZero.pos n) h, map_sub, sub_eq_zero]
  exact (mul_right_inj' Complex.I_ne_zero).symm

lemma slZero (h : IsPrimitiveRoot ζ n) (C : Finset (ZMod n)) (hc : ∀ c ∈ C, -c ∉ C)
    (v : ZMod n) {d : ℕ} (hd : 0 < d) (hv : IsPrimitiveRoot (slχ ζ v) d) :
    (∀ k : ℕ, (slH C ^ k) v 0 = 0) ↔ ∀ j, cyclotomic d ℚ ∣ slP C j := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have ht (k : ℕ) : (slH C ^ k) v 0 = 0 ↔
      ∑ j, slL ζ C j ^ k * slχ ζ (v*j) = 0 := by
    rw [← slPowers h C hc, mul_eq_zero, or_iff_left hn]
  simp_rw [ht]
  rw [slSep (slL ζ C) (fun j => slχ ζ (v*j))]
  apply forall_congr'
  intro j
  rw [slCycl hd hv]
  unfold slP
  rw [map_sum]
  apply iff_of_eq
  congr 1
  apply sum_congr rfl
  intro i _
  rw [slEq h,slMul h]
  split <;> simp

lemma slCharOrder (h : IsPrimitiveRoot ζ n) (v : ZMod n) :
    orderOf (slχ ζ v) ∣ n ∧ (orderOf (slχ ζ v) = n ↔ v.val.Coprime n) := by
  constructor
  · apply orderOf_dvd_of_pow_eq_one
    unfold slχ
    rw [← pow_mul,mul_comm,pow_mul,h.pow_eq_one,one_pow]
  · rw [← h.pow_iff_coprime (NeZero.pos n) v.val]
    unfold slχ
    constructor
    · intro e
      exact Eq.mp (congrArg (IsPrimitiveRoot (ζ ^ v.val)) e)
        (IsPrimitiveRoot.orderOf (ζ ^ v.val))
    · intro hh
      exact hh.eq_orderOf.symm

lemma slAllOrders (h : IsPrimitiveRoot ζ n) {d : ℕ} (hd : d ∣ n) :
    ∃ v : ZMod n, IsPrimitiveRoot (slχ ζ v) d := by
  refine ⟨↑(n/d), ?_⟩
  unfold slχ
  rw [ZMod.val_natCast, slMod h]
  exact h.pow (NeZero.pos n) (Nat.div_mul_cancel hd).symm


theorem wishpool_solution : wishpool_target_prop := by
  intro n inst C _ hc _
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑n)
  have h : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  change (∀ v : ZMod n, (∀ k : ℕ, (slH C ^ k) v 0 = 0) ↔ v.val.Coprime n) ↔
    (∀ d : ℕ, d ∣ n → ((∀ j, cyclotomic d ℚ ∣ slP C j) ↔ d = n))
  constructor
  · intro hyp d hd
    obtain ⟨v,hv⟩ := slAllOrders h hd
    rw [← slZero h C hc v (Nat.pos_of_dvd_of_pos hd (NeZero.pos n)) hv, hyp v,
      ← (slCharOrder h v).2,hv.eq_orderOf.symm]
  · intro hyp v
    obtain ⟨hd,he⟩ := slCharOrder h v
    rw [slZero h C hc v (Nat.pos_of_dvd_of_pos hd (NeZero.pos n))
      (IsPrimitiveRoot.orderOf _), hyp _ hd, he]
