structure Residue_SSSP : sig
  datatype int = Int_of_integer of IntInf.int
  val integer_of_int : int -> IntInf.int
  type num
  type nat
  datatype shortest_path_result = Negative_Cycle | Overflow |
    Distances of (int option) list
  val nat_of_integer : IntInf.int -> nat
  val residue_sssp :
    nat -> (nat * (nat * int)) list -> nat -> shortest_path_result option
  val direct_residue :
    nat -> nat list -> nat list -> int list -> (int list) option
end = struct

datatype int = Int_of_integer of IntInf.int;

fun integer_of_int (Int_of_integer k) = k;

fun equal_inta k l = (((integer_of_int k) : IntInf.int) = (integer_of_int l));

type 'a equal = {equal : 'a -> 'a -> bool};
val equal = #equal : 'a equal -> 'a -> 'a -> bool;

val equal_int = {equal = equal_inta} : int equal;

fun times_inta k l =
  Int_of_integer (IntInf.* (integer_of_int k, integer_of_int l));

type 'a times = {times : 'a -> 'a -> 'a};
val times = #times : 'a times -> 'a -> 'a -> 'a;

type 'a dvd = {times_dvd : 'a times};
val times_dvd = #times_dvd : 'a dvd -> 'a times;

val times_int = {times = times_inta} : int times;

val dvd_int = {times_dvd = times_int} : int dvd;

datatype num = One | Bit0 of num | Bit1 of num;

val one_inta : int = Int_of_integer (1 : IntInf.int);

type 'a one = {one : 'a};
val one = #one : 'a one -> 'a;

val one_int = {one = one_inta} : int one;

fun plus_inta k l =
  Int_of_integer (IntInf.+ (integer_of_int k, integer_of_int l));

type 'a plus = {plus : 'a -> 'a -> 'a};
val plus = #plus : 'a plus -> 'a -> 'a -> 'a;

val plus_int = {plus = plus_inta} : int plus;

val zero_inta : int = Int_of_integer (0 : IntInf.int);

type 'a zero = {zero : 'a};
val zero = #zero : 'a zero -> 'a;

val zero_int = {zero = zero_inta} : int zero;

type 'a semigroup_add = {plus_semigroup_add : 'a plus};
val plus_semigroup_add = #plus_semigroup_add : 'a semigroup_add -> 'a plus;

type 'a numeral =
  {one_numeral : 'a one, semigroup_add_numeral : 'a semigroup_add};
val one_numeral = #one_numeral : 'a numeral -> 'a one;
val semigroup_add_numeral = #semigroup_add_numeral :
  'a numeral -> 'a semigroup_add;

val semigroup_add_int = {plus_semigroup_add = plus_int} : int semigroup_add;

val numeral_int =
  {one_numeral = one_int, semigroup_add_numeral = semigroup_add_int} :
  int numeral;

type 'a power = {one_power : 'a one, times_power : 'a times};
val one_power = #one_power : 'a power -> 'a one;
val times_power = #times_power : 'a power -> 'a times;

val power_int = {one_power = one_int, times_power = times_int} : int power;

fun minus_inta k l =
  Int_of_integer (IntInf.- (integer_of_int k, integer_of_int l));

type 'a minus = {minus : 'a -> 'a -> 'a};
val minus = #minus : 'a minus -> 'a -> 'a -> 'a;

val minus_int = {minus = minus_inta} : int minus;

fun apsnd f (x, y) = (x, f y);

fun divmod_integer k l =
  (if ((k : IntInf.int) = (0 : IntInf.int))
    then ((0 : IntInf.int), (0 : IntInf.int))
    else (if IntInf.< ((0 : IntInf.int), l)
           then (if IntInf.< ((0 : IntInf.int), k)
                  then IntInf.divMod (IntInf.abs k, IntInf.abs l)
                  else let
                         val (r, s) =
                           IntInf.divMod (IntInf.abs k, IntInf.abs l);
                       in
                         (if ((s : IntInf.int) = (0 : IntInf.int))
                           then (IntInf.~ r, (0 : IntInf.int))
                           else (IntInf.- (IntInf.~ r, (1 : IntInf.int)),
                                  IntInf.- (l, s)))
                       end)
           else (if ((l : IntInf.int) = (0 : IntInf.int))
                  then ((0 : IntInf.int), k)
                  else apsnd IntInf.~
                         (if IntInf.< (k, (0 : IntInf.int))
                           then IntInf.divMod (IntInf.abs k, IntInf.abs l)
                           else let
                                  val (r, s) =
                                    IntInf.divMod (IntInf.abs k, IntInf.abs l);
                                in
                                  (if ((s : IntInf.int) = (0 : IntInf.int))
                                    then (IntInf.~ r, (0 : IntInf.int))
                                    else (IntInf.- (IntInf.~
              r, (1 : IntInf.int)),
   IntInf.- (IntInf.~ l, s)))
                                end))));

fun fst (x1, x2) = x1;

fun divide_integer k l = fst (divmod_integer k l);

fun divide_inta k l =
  Int_of_integer (divide_integer (integer_of_int k) (integer_of_int l));

type 'a divide = {divide : 'a -> 'a -> 'a};
val divide = #divide : 'a divide -> 'a -> 'a -> 'a;

val divide_int = {divide = divide_inta} : int divide;

fun snd (x1, x2) = x2;

fun modulo_integer k l = snd (divmod_integer k l);

fun modulo_inta k l =
  Int_of_integer (modulo_integer (integer_of_int k) (integer_of_int l));

type 'a modulo =
  {divide_modulo : 'a divide, dvd_modulo : 'a dvd, modulo : 'a -> 'a -> 'a};
val divide_modulo = #divide_modulo : 'a modulo -> 'a divide;
val dvd_modulo = #dvd_modulo : 'a modulo -> 'a dvd;
val modulo = #modulo : 'a modulo -> 'a -> 'a -> 'a;

val modulo_int =
  {divide_modulo = divide_int, dvd_modulo = dvd_int, modulo = modulo_inta} :
  int modulo;

fun less_eq_int k l = IntInf.<= (integer_of_int k, integer_of_int l);

type 'a ord = {less_eq : 'a -> 'a -> bool, less : 'a -> 'a -> bool};
val less_eq = #less_eq : 'a ord -> 'a -> 'a -> bool;
val less = #less : 'a ord -> 'a -> 'a -> bool;

fun less_int k l = IntInf.< (integer_of_int k, integer_of_int l);

val ord_int = {less_eq = less_eq_int, less = less_int} : int ord;

type 'a ab_semigroup_add = {semigroup_add_ab_semigroup_add : 'a semigroup_add};
val semigroup_add_ab_semigroup_add = #semigroup_add_ab_semigroup_add :
  'a ab_semigroup_add -> 'a semigroup_add;

type 'a monoid_add =
  {semigroup_add_monoid_add : 'a semigroup_add, zero_monoid_add : 'a zero};
val semigroup_add_monoid_add = #semigroup_add_monoid_add :
  'a monoid_add -> 'a semigroup_add;
val zero_monoid_add = #zero_monoid_add : 'a monoid_add -> 'a zero;

type 'a comm_monoid_add =
  {ab_semigroup_add_comm_monoid_add : 'a ab_semigroup_add,
    monoid_add_comm_monoid_add : 'a monoid_add};
val ab_semigroup_add_comm_monoid_add = #ab_semigroup_add_comm_monoid_add :
  'a comm_monoid_add -> 'a ab_semigroup_add;
val monoid_add_comm_monoid_add = #monoid_add_comm_monoid_add :
  'a comm_monoid_add -> 'a monoid_add;

type 'a mult_zero = {times_mult_zero : 'a times, zero_mult_zero : 'a zero};
val times_mult_zero = #times_mult_zero : 'a mult_zero -> 'a times;
val zero_mult_zero = #zero_mult_zero : 'a mult_zero -> 'a zero;

type 'a semigroup_mult = {times_semigroup_mult : 'a times};
val times_semigroup_mult = #times_semigroup_mult :
  'a semigroup_mult -> 'a times;

type 'a semiring =
  {ab_semigroup_add_semiring : 'a ab_semigroup_add,
    semigroup_mult_semiring : 'a semigroup_mult};
val ab_semigroup_add_semiring = #ab_semigroup_add_semiring :
  'a semiring -> 'a ab_semigroup_add;
val semigroup_mult_semiring = #semigroup_mult_semiring :
  'a semiring -> 'a semigroup_mult;

type 'a semiring_0 =
  {comm_monoid_add_semiring_0 : 'a comm_monoid_add,
    mult_zero_semiring_0 : 'a mult_zero, semiring_semiring_0 : 'a semiring};
val comm_monoid_add_semiring_0 = #comm_monoid_add_semiring_0 :
  'a semiring_0 -> 'a comm_monoid_add;
val mult_zero_semiring_0 = #mult_zero_semiring_0 :
  'a semiring_0 -> 'a mult_zero;
val semiring_semiring_0 = #semiring_semiring_0 : 'a semiring_0 -> 'a semiring;

type 'a semiring_no_zero_divisors =
  {semiring_0_semiring_no_zero_divisors : 'a semiring_0};
val semiring_0_semiring_no_zero_divisors = #semiring_0_semiring_no_zero_divisors
  : 'a semiring_no_zero_divisors -> 'a semiring_0;

type 'a monoid_mult =
  {semigroup_mult_monoid_mult : 'a semigroup_mult,
    power_monoid_mult : 'a power};
val semigroup_mult_monoid_mult = #semigroup_mult_monoid_mult :
  'a monoid_mult -> 'a semigroup_mult;
val power_monoid_mult = #power_monoid_mult : 'a monoid_mult -> 'a power;

type 'a semiring_numeral =
  {monoid_mult_semiring_numeral : 'a monoid_mult,
    numeral_semiring_numeral : 'a numeral,
    semiring_semiring_numeral : 'a semiring};
val monoid_mult_semiring_numeral = #monoid_mult_semiring_numeral :
  'a semiring_numeral -> 'a monoid_mult;
val numeral_semiring_numeral = #numeral_semiring_numeral :
  'a semiring_numeral -> 'a numeral;
val semiring_semiring_numeral = #semiring_semiring_numeral :
  'a semiring_numeral -> 'a semiring;

type 'a zero_neq_one = {one_zero_neq_one : 'a one, zero_zero_neq_one : 'a zero};
val one_zero_neq_one = #one_zero_neq_one : 'a zero_neq_one -> 'a one;
val zero_zero_neq_one = #zero_zero_neq_one : 'a zero_neq_one -> 'a zero;

type 'a semiring_1 =
  {semiring_numeral_semiring_1 : 'a semiring_numeral,
    semiring_0_semiring_1 : 'a semiring_0,
    zero_neq_one_semiring_1 : 'a zero_neq_one};
val semiring_numeral_semiring_1 = #semiring_numeral_semiring_1 :
  'a semiring_1 -> 'a semiring_numeral;
val semiring_0_semiring_1 = #semiring_0_semiring_1 :
  'a semiring_1 -> 'a semiring_0;
val zero_neq_one_semiring_1 = #zero_neq_one_semiring_1 :
  'a semiring_1 -> 'a zero_neq_one;

type 'a semiring_1_no_zero_divisors =
  {semiring_1_semiring_1_no_zero_divisors : 'a semiring_1,
    semiring_no_zero_divisors_semiring_1_no_zero_divisors :
      'a semiring_no_zero_divisors};
val semiring_1_semiring_1_no_zero_divisors =
  #semiring_1_semiring_1_no_zero_divisors :
  'a semiring_1_no_zero_divisors -> 'a semiring_1;
val semiring_no_zero_divisors_semiring_1_no_zero_divisors =
  #semiring_no_zero_divisors_semiring_1_no_zero_divisors :
  'a semiring_1_no_zero_divisors -> 'a semiring_no_zero_divisors;

type 'a cancel_semigroup_add =
  {semigroup_add_cancel_semigroup_add : 'a semigroup_add};
val semigroup_add_cancel_semigroup_add = #semigroup_add_cancel_semigroup_add :
  'a cancel_semigroup_add -> 'a semigroup_add;

type 'a cancel_ab_semigroup_add =
  {ab_semigroup_add_cancel_ab_semigroup_add : 'a ab_semigroup_add,
    cancel_semigroup_add_cancel_ab_semigroup_add : 'a cancel_semigroup_add,
    minus_cancel_ab_semigroup_add : 'a minus};
val ab_semigroup_add_cancel_ab_semigroup_add =
  #ab_semigroup_add_cancel_ab_semigroup_add :
  'a cancel_ab_semigroup_add -> 'a ab_semigroup_add;
val cancel_semigroup_add_cancel_ab_semigroup_add =
  #cancel_semigroup_add_cancel_ab_semigroup_add :
  'a cancel_ab_semigroup_add -> 'a cancel_semigroup_add;
val minus_cancel_ab_semigroup_add = #minus_cancel_ab_semigroup_add :
  'a cancel_ab_semigroup_add -> 'a minus;

type 'a cancel_comm_monoid_add =
  {cancel_ab_semigroup_add_cancel_comm_monoid_add : 'a cancel_ab_semigroup_add,
    comm_monoid_add_cancel_comm_monoid_add : 'a comm_monoid_add};
val cancel_ab_semigroup_add_cancel_comm_monoid_add =
  #cancel_ab_semigroup_add_cancel_comm_monoid_add :
  'a cancel_comm_monoid_add -> 'a cancel_ab_semigroup_add;
val comm_monoid_add_cancel_comm_monoid_add =
  #comm_monoid_add_cancel_comm_monoid_add :
  'a cancel_comm_monoid_add -> 'a comm_monoid_add;

type 'a semiring_0_cancel =
  {cancel_comm_monoid_add_semiring_0_cancel : 'a cancel_comm_monoid_add,
    semiring_0_semiring_0_cancel : 'a semiring_0};
val cancel_comm_monoid_add_semiring_0_cancel =
  #cancel_comm_monoid_add_semiring_0_cancel :
  'a semiring_0_cancel -> 'a cancel_comm_monoid_add;
val semiring_0_semiring_0_cancel = #semiring_0_semiring_0_cancel :
  'a semiring_0_cancel -> 'a semiring_0;

type 'a ab_semigroup_mult =
  {semigroup_mult_ab_semigroup_mult : 'a semigroup_mult};
val semigroup_mult_ab_semigroup_mult = #semigroup_mult_ab_semigroup_mult :
  'a ab_semigroup_mult -> 'a semigroup_mult;

type 'a comm_semiring =
  {ab_semigroup_mult_comm_semiring : 'a ab_semigroup_mult,
    semiring_comm_semiring : 'a semiring};
val ab_semigroup_mult_comm_semiring = #ab_semigroup_mult_comm_semiring :
  'a comm_semiring -> 'a ab_semigroup_mult;
val semiring_comm_semiring = #semiring_comm_semiring :
  'a comm_semiring -> 'a semiring;

type 'a comm_semiring_0 =
  {comm_semiring_comm_semiring_0 : 'a comm_semiring,
    semiring_0_comm_semiring_0 : 'a semiring_0};
val comm_semiring_comm_semiring_0 = #comm_semiring_comm_semiring_0 :
  'a comm_semiring_0 -> 'a comm_semiring;
val semiring_0_comm_semiring_0 = #semiring_0_comm_semiring_0 :
  'a comm_semiring_0 -> 'a semiring_0;

type 'a comm_semiring_0_cancel =
  {comm_semiring_0_comm_semiring_0_cancel : 'a comm_semiring_0,
    semiring_0_cancel_comm_semiring_0_cancel : 'a semiring_0_cancel};
val comm_semiring_0_comm_semiring_0_cancel =
  #comm_semiring_0_comm_semiring_0_cancel :
  'a comm_semiring_0_cancel -> 'a comm_semiring_0;
val semiring_0_cancel_comm_semiring_0_cancel =
  #semiring_0_cancel_comm_semiring_0_cancel :
  'a comm_semiring_0_cancel -> 'a semiring_0_cancel;

type 'a semiring_1_cancel =
  {semiring_0_cancel_semiring_1_cancel : 'a semiring_0_cancel,
    semiring_1_semiring_1_cancel : 'a semiring_1};
val semiring_0_cancel_semiring_1_cancel = #semiring_0_cancel_semiring_1_cancel :
  'a semiring_1_cancel -> 'a semiring_0_cancel;
val semiring_1_semiring_1_cancel = #semiring_1_semiring_1_cancel :
  'a semiring_1_cancel -> 'a semiring_1;

type 'a comm_monoid_mult =
  {ab_semigroup_mult_comm_monoid_mult : 'a ab_semigroup_mult,
    monoid_mult_comm_monoid_mult : 'a monoid_mult,
    dvd_comm_monoid_mult : 'a dvd};
val ab_semigroup_mult_comm_monoid_mult = #ab_semigroup_mult_comm_monoid_mult :
  'a comm_monoid_mult -> 'a ab_semigroup_mult;
val monoid_mult_comm_monoid_mult = #monoid_mult_comm_monoid_mult :
  'a comm_monoid_mult -> 'a monoid_mult;
val dvd_comm_monoid_mult = #dvd_comm_monoid_mult :
  'a comm_monoid_mult -> 'a dvd;

type 'a comm_semiring_1 =
  {comm_monoid_mult_comm_semiring_1 : 'a comm_monoid_mult,
    comm_semiring_0_comm_semiring_1 : 'a comm_semiring_0,
    semiring_1_comm_semiring_1 : 'a semiring_1};
val comm_monoid_mult_comm_semiring_1 = #comm_monoid_mult_comm_semiring_1 :
  'a comm_semiring_1 -> 'a comm_monoid_mult;
val comm_semiring_0_comm_semiring_1 = #comm_semiring_0_comm_semiring_1 :
  'a comm_semiring_1 -> 'a comm_semiring_0;
val semiring_1_comm_semiring_1 = #semiring_1_comm_semiring_1 :
  'a comm_semiring_1 -> 'a semiring_1;

type 'a comm_semiring_1_cancel =
  {comm_semiring_0_cancel_comm_semiring_1_cancel : 'a comm_semiring_0_cancel,
    comm_semiring_1_comm_semiring_1_cancel : 'a comm_semiring_1,
    semiring_1_cancel_comm_semiring_1_cancel : 'a semiring_1_cancel};
val comm_semiring_0_cancel_comm_semiring_1_cancel =
  #comm_semiring_0_cancel_comm_semiring_1_cancel :
  'a comm_semiring_1_cancel -> 'a comm_semiring_0_cancel;
val comm_semiring_1_comm_semiring_1_cancel =
  #comm_semiring_1_comm_semiring_1_cancel :
  'a comm_semiring_1_cancel -> 'a comm_semiring_1;
val semiring_1_cancel_comm_semiring_1_cancel =
  #semiring_1_cancel_comm_semiring_1_cancel :
  'a comm_semiring_1_cancel -> 'a semiring_1_cancel;

type 'a semidom =
  {comm_semiring_1_cancel_semidom : 'a comm_semiring_1_cancel,
    semiring_1_no_zero_divisors_semidom : 'a semiring_1_no_zero_divisors};
val comm_semiring_1_cancel_semidom = #comm_semiring_1_cancel_semidom :
  'a semidom -> 'a comm_semiring_1_cancel;
val semiring_1_no_zero_divisors_semidom = #semiring_1_no_zero_divisors_semidom :
  'a semidom -> 'a semiring_1_no_zero_divisors;

val ab_semigroup_add_int = {semigroup_add_ab_semigroup_add = semigroup_add_int}
  : int ab_semigroup_add;

val monoid_add_int =
  {semigroup_add_monoid_add = semigroup_add_int, zero_monoid_add = zero_int} :
  int monoid_add;

val comm_monoid_add_int =
  {ab_semigroup_add_comm_monoid_add = ab_semigroup_add_int,
    monoid_add_comm_monoid_add = monoid_add_int}
  : int comm_monoid_add;

val mult_zero_int = {times_mult_zero = times_int, zero_mult_zero = zero_int} :
  int mult_zero;

val semigroup_mult_int = {times_semigroup_mult = times_int} :
  int semigroup_mult;

val semiring_int =
  {ab_semigroup_add_semiring = ab_semigroup_add_int,
    semigroup_mult_semiring = semigroup_mult_int}
  : int semiring;

val semiring_0_int =
  {comm_monoid_add_semiring_0 = comm_monoid_add_int,
    mult_zero_semiring_0 = mult_zero_int, semiring_semiring_0 = semiring_int}
  : int semiring_0;

val semiring_no_zero_divisors_int =
  {semiring_0_semiring_no_zero_divisors = semiring_0_int} :
  int semiring_no_zero_divisors;

val monoid_mult_int =
  {semigroup_mult_monoid_mult = semigroup_mult_int,
    power_monoid_mult = power_int}
  : int monoid_mult;

val semiring_numeral_int =
  {monoid_mult_semiring_numeral = monoid_mult_int,
    numeral_semiring_numeral = numeral_int,
    semiring_semiring_numeral = semiring_int}
  : int semiring_numeral;

val zero_neq_one_int =
  {one_zero_neq_one = one_int, zero_zero_neq_one = zero_int} : int zero_neq_one;

val semiring_1_int =
  {semiring_numeral_semiring_1 = semiring_numeral_int,
    semiring_0_semiring_1 = semiring_0_int,
    zero_neq_one_semiring_1 = zero_neq_one_int}
  : int semiring_1;

val semiring_1_no_zero_divisors_int =
  {semiring_1_semiring_1_no_zero_divisors = semiring_1_int,
    semiring_no_zero_divisors_semiring_1_no_zero_divisors =
      semiring_no_zero_divisors_int}
  : int semiring_1_no_zero_divisors;

val cancel_semigroup_add_int =
  {semigroup_add_cancel_semigroup_add = semigroup_add_int} :
  int cancel_semigroup_add;

val cancel_ab_semigroup_add_int =
  {ab_semigroup_add_cancel_ab_semigroup_add = ab_semigroup_add_int,
    cancel_semigroup_add_cancel_ab_semigroup_add = cancel_semigroup_add_int,
    minus_cancel_ab_semigroup_add = minus_int}
  : int cancel_ab_semigroup_add;

val cancel_comm_monoid_add_int =
  {cancel_ab_semigroup_add_cancel_comm_monoid_add = cancel_ab_semigroup_add_int,
    comm_monoid_add_cancel_comm_monoid_add = comm_monoid_add_int}
  : int cancel_comm_monoid_add;

val semiring_0_cancel_int =
  {cancel_comm_monoid_add_semiring_0_cancel = cancel_comm_monoid_add_int,
    semiring_0_semiring_0_cancel = semiring_0_int}
  : int semiring_0_cancel;

val ab_semigroup_mult_int =
  {semigroup_mult_ab_semigroup_mult = semigroup_mult_int} :
  int ab_semigroup_mult;

val comm_semiring_int =
  {ab_semigroup_mult_comm_semiring = ab_semigroup_mult_int,
    semiring_comm_semiring = semiring_int}
  : int comm_semiring;

val comm_semiring_0_int =
  {comm_semiring_comm_semiring_0 = comm_semiring_int,
    semiring_0_comm_semiring_0 = semiring_0_int}
  : int comm_semiring_0;

val comm_semiring_0_cancel_int =
  {comm_semiring_0_comm_semiring_0_cancel = comm_semiring_0_int,
    semiring_0_cancel_comm_semiring_0_cancel = semiring_0_cancel_int}
  : int comm_semiring_0_cancel;

val semiring_1_cancel_int =
  {semiring_0_cancel_semiring_1_cancel = semiring_0_cancel_int,
    semiring_1_semiring_1_cancel = semiring_1_int}
  : int semiring_1_cancel;

val comm_monoid_mult_int =
  {ab_semigroup_mult_comm_monoid_mult = ab_semigroup_mult_int,
    monoid_mult_comm_monoid_mult = monoid_mult_int,
    dvd_comm_monoid_mult = dvd_int}
  : int comm_monoid_mult;

val comm_semiring_1_int =
  {comm_monoid_mult_comm_semiring_1 = comm_monoid_mult_int,
    comm_semiring_0_comm_semiring_1 = comm_semiring_0_int,
    semiring_1_comm_semiring_1 = semiring_1_int}
  : int comm_semiring_1;

val comm_semiring_1_cancel_int =
  {comm_semiring_0_cancel_comm_semiring_1_cancel = comm_semiring_0_cancel_int,
    comm_semiring_1_comm_semiring_1_cancel = comm_semiring_1_int,
    semiring_1_cancel_comm_semiring_1_cancel = semiring_1_cancel_int}
  : int comm_semiring_1_cancel;

val semidom_int =
  {comm_semiring_1_cancel_semidom = comm_semiring_1_cancel_int,
    semiring_1_no_zero_divisors_semidom = semiring_1_no_zero_divisors_int}
  : int semidom;

type 'a preorder = {ord_preorder : 'a ord};
val ord_preorder = #ord_preorder : 'a preorder -> 'a ord;

type 'a order = {preorder_order : 'a preorder};
val preorder_order = #preorder_order : 'a order -> 'a preorder;

val preorder_int = {ord_preorder = ord_int} : int preorder;

val order_int = {preorder_order = preorder_int} : int order;

type 'a linorder = {order_linorder : 'a order};
val order_linorder = #order_linorder : 'a linorder -> 'a order;

val linorder_int = {order_linorder = order_int} : int linorder;

type 'a semiring_no_zero_divisors_cancel =
  {semiring_no_zero_divisors_semiring_no_zero_divisors_cancel :
     'a semiring_no_zero_divisors};
val semiring_no_zero_divisors_semiring_no_zero_divisors_cancel =
  #semiring_no_zero_divisors_semiring_no_zero_divisors_cancel :
  'a semiring_no_zero_divisors_cancel -> 'a semiring_no_zero_divisors;

type 'a semidom_divide =
  {divide_semidom_divide : 'a divide, semidom_semidom_divide : 'a semidom,
    semiring_no_zero_divisors_cancel_semidom_divide :
      'a semiring_no_zero_divisors_cancel};
val divide_semidom_divide = #divide_semidom_divide :
  'a semidom_divide -> 'a divide;
val semidom_semidom_divide = #semidom_semidom_divide :
  'a semidom_divide -> 'a semidom;
val semiring_no_zero_divisors_cancel_semidom_divide =
  #semiring_no_zero_divisors_cancel_semidom_divide :
  'a semidom_divide -> 'a semiring_no_zero_divisors_cancel;

val semiring_no_zero_divisors_cancel_int =
  {semiring_no_zero_divisors_semiring_no_zero_divisors_cancel =
     semiring_no_zero_divisors_int}
  : int semiring_no_zero_divisors_cancel;

val semidom_divide_int =
  {divide_semidom_divide = divide_int, semidom_semidom_divide = semidom_int,
    semiring_no_zero_divisors_cancel_semidom_divide =
      semiring_no_zero_divisors_cancel_int}
  : int semidom_divide;

type 'a algebraic_semidom =
  {semidom_divide_algebraic_semidom : 'a semidom_divide};
val semidom_divide_algebraic_semidom = #semidom_divide_algebraic_semidom :
  'a algebraic_semidom -> 'a semidom_divide;

type 'a semiring_modulo =
  {comm_semiring_1_cancel_semiring_modulo : 'a comm_semiring_1_cancel,
    modulo_semiring_modulo : 'a modulo};
val comm_semiring_1_cancel_semiring_modulo =
  #comm_semiring_1_cancel_semiring_modulo :
  'a semiring_modulo -> 'a comm_semiring_1_cancel;
val modulo_semiring_modulo = #modulo_semiring_modulo :
  'a semiring_modulo -> 'a modulo;

type 'a semidom_modulo =
  {algebraic_semidom_semidom_modulo : 'a algebraic_semidom,
    semiring_modulo_semidom_modulo : 'a semiring_modulo};
val algebraic_semidom_semidom_modulo = #algebraic_semidom_semidom_modulo :
  'a semidom_modulo -> 'a algebraic_semidom;
val semiring_modulo_semidom_modulo = #semiring_modulo_semidom_modulo :
  'a semidom_modulo -> 'a semiring_modulo;

val algebraic_semidom_int =
  {semidom_divide_algebraic_semidom = semidom_divide_int} :
  int algebraic_semidom;

val semiring_modulo_int =
  {comm_semiring_1_cancel_semiring_modulo = comm_semiring_1_cancel_int,
    modulo_semiring_modulo = modulo_int}
  : int semiring_modulo;

val semidom_modulo_int =
  {algebraic_semidom_semidom_modulo = algebraic_semidom_int,
    semiring_modulo_semidom_modulo = semiring_modulo_int}
  : int semidom_modulo;

datatype nat = Nat of IntInf.int;

fun integer_of_nat (Nat x) = x;

fun equal_nata m n = (((integer_of_nat m) : IntInf.int) = (integer_of_nat n));

val equal_nat = {equal = equal_nata} : nat equal;

val one_nata : nat = Nat (1 : IntInf.int);

val one_nat = {one = one_nata} : nat one;

fun plus_nata m n = Nat (IntInf.+ (integer_of_nat m, integer_of_nat n));

val plus_nat = {plus = plus_nata} : nat plus;

val zero_nata : nat = Nat (0 : IntInf.int);

val zero_nat = {zero = zero_nata} : nat zero;

fun times_nata m n = Nat (IntInf.* (integer_of_nat m, integer_of_nat n));

val times_nat = {times = times_nata} : nat times;

val power_nat = {one_power = one_nat, times_power = times_nat} : nat power;

fun less_eq_nat m n = IntInf.<= (integer_of_nat m, integer_of_nat n);

fun less_nat m n = IntInf.< (integer_of_nat m, integer_of_nat n);

val ord_nat = {less_eq = less_eq_nat, less = less_nat} : nat ord;

val semigroup_add_nat = {plus_semigroup_add = plus_nat} : nat semigroup_add;

val monoid_add_nat =
  {semigroup_add_monoid_add = semigroup_add_nat, zero_monoid_add = zero_nat} :
  nat monoid_add;

val one_integera : IntInf.int = (1 : IntInf.int);

val one_integer = {one = one_integera} : IntInf.int one;

val times_integer = {times = (fn a => fn b => IntInf.* (a, b))} :
  IntInf.int times;

val power_integer = {one_power = one_integer, times_power = times_integer} :
  IntInf.int power;

val ord_integer =
  {less_eq = (fn a => fn b => IntInf.<= (a, b)),
    less = (fn a => fn b => IntInf.< (a, b))}
  : IntInf.int ord;

datatype 'a set = Set of 'a list | Coset of 'a list;

datatype sres = SNeg | SPrice of int list | SBug;

datatype dfs_event = Discover of nat | Finish of nat;

datatype mresult = Return of int list | NegCycle;

datatype 'a call = Call of 'a set * nat * 'a call list;

datatype lresult = Light of nat * nat | Heavy | Unfinished | Faila;

datatype outcome = Accept of nat * nat list * nat list | BothHeavy | Stuck;

datatype kres = KOk of (nat list * int list) list * nat call list |
  KNeg of nat call list;

datatype shortest_path_result = Negative_Cycle | Overflow |
  Distances of (int option) list;

datatype gres = GNeg | GDone of int list | GMore;

fun id x = (fn xa => xa) x;

fun eq A_ a b = equal A_ a b;

fun max A_ a b = (if less_eq A_ a b then b else a);

fun nat k = Nat (max ord_integer (0 : IntInf.int) (integer_of_int k));

fun suc n = plus_nata n one_nata;

fun minus_nat m n =
  Nat (max ord_integer (0 : IntInf.int)
        (IntInf.- (integer_of_nat m, integer_of_nat n)));

fun nth (x :: xs) n =
  (if equal_nata n zero_nata then x else nth xs (minus_nat n one_nata));

fun fold f (x :: xs) s = fold f xs (f x s)
  | fold f [] s = s;

fun rev xs = fold (fn a => fn b => a :: b) xs [];

fun upt i j = (if less_nat i j then i :: upt (suc i) j else []);

fun zip (x :: xs) (y :: ys) = (x, y) :: zip xs ys
  | zip xs [] = []
  | zip [] ys = [];

fun null [] = true
  | null (x :: xs) = false;

fun last (x :: xs) = (if null xs then x else last xs);

fun maps f [] = []
  | maps f (x :: xs) = f x @ maps f xs;

fun take n [] = []
  | take n (x :: xs) =
    (if equal_nata n zero_nata then []
      else x :: take (minus_nat n one_nata) xs);

fun foldr f [] = id
  | foldr f (x :: xs) = f x o foldr f xs;

fun map_of A_ ((l, v) :: ps) k = (if eq A_ l k then SOME v else map_of A_ ps k)
  | map_of A_ [] k = NONE;

fun removeAll A_ x [] = []
  | removeAll A_ x (y :: xs) =
    (if eq A_ x y then removeAll A_ x xs else y :: removeAll A_ x xs);

fun membera A_ [] y = false
  | membera A_ (x :: xs) y = eq A_ x y orelse membera A_ xs y;

fun inserta A_ x xs = (if membera A_ xs x then xs else x :: xs);

fun insert A_ x (Coset xs) = Coset (removeAll A_ x xs)
  | insert A_ x (Set xs) = Set (inserta A_ x xs);

fun member A_ x (Coset xs) = not (membera A_ xs x)
  | member A_ x (Set xs) = membera A_ xs x;

fun fun_upd A_ f a b = (fn x => (if eq A_ x a then b else f x));

fun concat xss = foldr (fn a => fn b => a @ b) xss [];

fun filter p [] = []
  | filter p (x :: xs) = (if p x then x :: filter p xs else filter p xs);

fun bind NONE f = NONE
  | bind (SOME x) f = f x;

fun butlast [] = []
  | butlast (x :: xs) = (if null xs then [] else x :: butlast xs);

fun remdups A_ [] = []
  | remdups A_ (x :: xs) =
    (if membera A_ xs x then remdups A_ xs else x :: remdups A_ xs);

fun map f [] = []
  | map f (x21 :: x22) = f x21 :: map f x22;

fun gen_length n (x :: xs) = gen_length (suc n) xs
  | gen_length n [] = n;

fun size_list x = gen_length zero_nata x;

fun nat_of_integer k = Nat (max ord_integer (0 : IntInf.int) k);

fun lchild i =
  plus_nata (times_nata (nat_of_integer (2 : IntInf.int)) i) one_nata;

fun min_child h i =
  (if less_nat (suc (lchild i)) (size_list h) andalso
        less_int (fst (nth h (suc (lchild i)))) (fst (nth h (lchild i)))
    then suc (lchild i) else lchild i);

fun list_update [] i y = []
  | list_update (x :: xs) i y =
    (if equal_nata i zero_nata then y :: xs
      else x :: list_update xs (minus_nat i one_nata) y);

fun swap h i j = list_update (list_update h i (nth h j)) j (nth h i);

fun sift_down h i =
  (if less_eq_nat (size_list h) (lchild i) then h
    else (if less_int (fst (nth h (min_child h i))) (fst (nth h i))
           then sift_down (swap h i (min_child h i)) (min_child h i) else h));

fun pop h =
  (if less_eq_nat (size_list h) one_nata then []
    else sift_down (list_update (butlast h) zero_nata (last h)) zero_nata);

fun replicate n x =
  (if equal_nata n zero_nata then []
    else x :: replicate (minus_nat n one_nata) x);

fun takeWhile p [] = []
  | takeWhile p (x :: xs) = (if p x then x :: takeWhile p xs else []);

fun is_none (SOME x) = false
  | is_none NONE = true;

fun out_edges st u = upt (nth st u) (nth st (suc u));

fun deg st u = size_list (out_edges st u);

fun divide_nat m n = Nat (divide_integer (integer_of_nat m) (integer_of_nat n));

fun parent i =
  divide_nat (minus_nat i one_nata) (nat_of_integer (2 : IntInf.int));

fun sift_up h i =
  (if equal_nata i zero_nata orelse less_eq_nat (size_list h) i then h
    else (if less_int (fst (nth h i)) (fst (nth h (parent i)))
           then sift_up (swap h i (parent i)) (parent i) else h));

fun push h x = sift_up (h @ [x]) (size_list h);

fun map_filter f [] = []
  | map_filter f (x :: xs) =
    (case f x of NONE => map_filter f xs | SOME y => y :: map_filter f xs);

fun arcs n st to w =
  maps (fn u => map (fn e => (u, (nth to e, nth w e))) (out_edges st u))
    (upt zero_nata n);

fun upto r ps = takeWhile (fn (k, _) => less_eq_int k r) ps;

fun the (SOME x2) = x2;

fun red to sc pr u e =
  minus_inta
    (plus_inta (plus_inta (nth sc e) (Int_of_integer (2 : IntInf.int)))
      (nth pr u))
    (nth pr (nth to e));

fun list_all p [] = true
  | list_all p (x :: xs) = p x andalso list_all p xs;

fun inc_le inc r = (case inc of NONE => false | SOME k => less_eq_int k r);

fun while_option b c s = (if b s then while_option b c (c s) else SOME s);

fun dstate0 n =
  (replicate n zero_inta,
    (list_update (replicate n false) zero_nata true, [(zero_inta, zero_nata)]));

fun relax_d to sc pr u k e =
  (fn (lab, (fin, h)) =>
    let
      val v = nth to e;
      val nk = plus_inta k (red to sc pr u e);
    in
      (if not (nth fin v) orelse less_int nk (nth lab v)
        then (list_update lab v nk, (list_update fin v true, push h (nk, v)))
        else (lab, (fin, h)))
    end);

fun settle st to sc pr u k s = fold (relax_d to sc pr u k) (out_edges st u) s;

fun dstep st to sc pr s =
  let
    val (lab, (fin, h)) = s;
    val (k, u) = nth h zero_nata;
  in
    (if equal_inta k (nth lab u) then settle st to sc pr u k (lab, (fin, pop h))
      else (lab, (fin, pop h)))
  end;

fun drun n st to sc pr =
  while_option (fn s => not (null (snd (snd s)))) (dstep st to sc pr)
    (dstate0 n);

fun bits x =
  (if equal_nata x zero_nata then zero_nata
    else suc (bits (divide_nat x (nat_of_integer (2 : IntInf.int)))));

fun dvd (A1_, A2_) a b =
  eq A1_
    (modulo ((modulo_semiring_modulo o semiring_modulo_semidom_modulo) A2_) b a)
    (zero ((zero_mult_zero o mult_zero_semiring_0 o semiring_0_semiring_1 o
             semiring_1_comm_semiring_1 o
             comm_semiring_1_comm_semiring_1_cancel o
             comm_semiring_1_cancel_semidom o semidom_semidom_divide o
             semidom_divide_algebraic_semidom o
             algebraic_semidom_semidom_modulo)
            A2_));

fun sum_list A_ xs =
  foldr (plus ((plus_semigroup_add o semigroup_add_monoid_add) A_)) xs
    (zero (zero_monoid_add A_));

fun vol_pts mass ps =
  sum_list monoid_add_nat (map (fn (_, a) => nth mass a) ps);

fun bucket_of low = (fn k => nat (minus_inta k low));

fun buckets0 k key0 low nb =
  fold (fn v => fn bk =>
         list_update bk (bucket_of low (nth key0 v))
           (nth bk (bucket_of low (nth key0 v)) @ [v]))
    (upt zero_nata k) (replicate nb []);

fun int_of_nat n = Int_of_integer (integer_of_nat n);

fun relax_arc low =
  (fn lev => fn (v, l) => fn (key, bk) =>
    (if less_int (plus_inta lev l) (nth key v)
      then (list_update key v (plus_inta lev l),
             list_update bk (bucket_of low (plus_inta lev l))
               (nth bk (bucket_of low (plus_inta lev l)) @ [v]))
      else (key, bk)));

fun dstepa down low =
  (fn (key, (bk, i)) =>
    (if null (nth bk i) then (key, (bk, suc i))
      else let
             val u = last (nth bk i);
             val bka = list_update bk i (butlast (nth bk i));
             val lev = plus_inta low (int_of_nat i);
           in
             (if not (equal_inta (nth key u) lev) then (key, (bka, i))
               else let
                      val (keya, bkb) =
                        fold (relax_arc low lev) (nth down u) (key, bka);
                    in
                      (keya, (bkb, i))
                    end)
           end));

fun druna k down key0 low nb =
  while_option (fn (_, (_, i)) => less_nat i nb) (dstepa down low)
    (key0, (buckets0 k key0 low nb, zero_nata));

fun cover_leaves d =
  map (fn (p, h) =>
        Call (Set p,
               (if h then divide_nat d (nat_of_integer (2 : IntInf.int))
                 else d),
               []));

val bot_set : 'a set = Set [];

fun kcons c t (KOk (chs, ts)) =
  KOk ((case c of NONE => chs | SOME x => x :: chs), t :: ts)
  | kcons c t (KNeg ts) = KNeg (t :: ts);

fun kids f d [] s = SOME (KOk ([], []), s)
  | kids f d (p :: ps) s =
    let
      val da =
        (if snd p then divide_nat d (nat_of_integer (2 : IntInf.int)) else d);
    in
      (if null (fst p)
        then bind (kids f d ps s)
               (fn (kr, sa) =>
                 SOME (kcons NONE (Call (bot_set, da, [])) kr, sa))
        else bind (f (fst p) da s)
               (fn a =>
                 (case a
                   of (Return lab, (t, s1)) =>
                     bind (kids f d ps s1)
                       (fn (kr, s2) =>
                         SOME (kcons (SOME (fst p, lab)) t kr, s2))
                   | (NegCycle, (t, s1)) =>
                     SOME (KNeg (t :: cover_leaves d ps), s1))))
    end;

fun all_interval_nat p i j =
  less_eq_nat j i orelse p i andalso all_interval_nat p (suc i) j;

fun modulo_nat m n = Nat (modulo_integer (integer_of_nat m) (integer_of_nat n));

fun fraction v a b =
  plus_nata (times_nata (divide_nat v b) a)
    (divide_nat (times_nata (modulo_nat v b) a) b);

fun rad d s j =
  int_of_nat (fraction d j (times_nata (nat_of_integer (64 : IntInf.int)) s));

fun sz mass pts d s j = vol_pts mass (upto (rad d s j) pts);

fun offsets rows =
  map (fn i => size_list (concat (take i rows)))
    (upt zero_nata (suc (size_list rows)));

fun heads es u =
  map_filter
    (fn x =>
      (if let
            val (xa, (_, _)) = x;
          in
            equal_nata xa u
          end
        then SOME let
                    val (_, (v, _)) = x;
                  in
                    v
                  end
        else NONE))
    es;

fun dfs_start es source =
  (map Discover (heads es source) @ [Finish source], ([source], []));

fun dfs_step es ([], (seen, ord)) = ([], (seen, ord))
  | dfs_step es (Finish v :: xs, (seen, ord)) = (xs, (seen, v :: ord))
  | dfs_step es (Discover v :: xs, (seen, ord)) =
    (if membera equal_nat seen v then (xs, (seen, ord))
      else (map Discover (heads es v) @ Finish v :: xs, (v :: seen, ord)));

fun dfs es source =
  while_option (fn s => not (null (fst s))) (dfs_step es) (dfs_start es source);

fun compact_id A_ ns v =
  the (map_of A_ (zip ns (upt zero_nata (size_list ns))) v);

fun cnt pts d s j = size_list (upto (rad d s j) pts);

fun edge_row A_ keys u =
  filter (fn i => eq A_ (nth keys i) u) (upt zero_nata (size_list keys));

fun blen eid cst = (fn e => max ord_int zero_inta (nth cst (nth eid e)));

fun brelax to eid cst ok cap t =
  (fn k => fn e => fn (lab, (seen, h)) =>
    let
      val u = nth to e;
      val nk = plus_inta k (blen eid cst e);
    in
      (if ok u andalso
            (less_eq_int nk cap andalso
              (not (equal_nata (nth seen u) t) orelse less_int nk (nth lab u)))
        then (list_update lab u nk, (list_update seen u t, push h (nk, u)))
        else (lab, (seen, h)))
    end);

fun bstep st to eid cst ok mass cap t =
  (fn (lab, (seen, (h, (pts, (bud, inc))))) =>
    let
      val (k, v) = nth h zero_nata;
    in
      (if not (equal_inta k (nth lab v))
        then (lab, (seen, (pop h, (pts, (bud, inc)))))
        else (if less_nat bud (nth mass v)
               then (lab, (seen, (pop h, (pts, (bud, SOME k)))))
               else let
                      val (laba, (seena, ha)) =
                        fold (brelax to eid cst ok cap t k) (out_edges st v)
                          (lab, (seen, pop h));
                    in
                      (laba,
                        (seena,
                          (ha, (pts @ [(k, v)],
                                 (minus_nat bud (nth mass v), inc)))))
                    end))
    end);

fun bdone x =
  (fn (_, (_, (h, (_, (_, inc))))) => null h orelse not (is_none inc)) x;

fun brun st to eid cst ok mass cap t =
  while_option (fn s => not (bdone s)) (bstep st to eid cst ok mass cap t);

fun cvs children j = fst (nth children j);

fun m children = size_list children;

fun orig index children =
  maps (fn j => map (nth index) (cvs children j)) (upt zero_nata (m children));

fun k index children = size_list (orig index children);

fun n vs = size_list vs;

fun min A_ a b = (if less_eq A_ a b then a else b);

fun power A_ a n =
  (if equal_nata n zero_nata then one (one_power A_)
    else times (times_power A_) a (power A_ a (minus_nat n one_nata)));

fun hrad d h j =
  int_of_nat
    (fraction d (plus_nata h j)
      (times_nata (nat_of_integer (64 : IntInf.int)) h));

fun hsz mass pts d h j = vol_pts mass (upto (hrad d h j) pts);

fun edge_rows n keys = map (edge_row equal_nat keys) (upt zero_nata n);

fun packed_adjacency n keys values =
  let
    val rows = edge_rows n keys;
    val ids = concat rows;
  in
    (offsets rows, (ids, map (nth values) ids))
  end;

fun compact_run_with core n cs ord =
  let
    val ef = map fst cs;
    val et = map (fst o snd) cs;
    val (st0, (oi, to0)) = packed_adjacency n ef et;
    val (st1, (ii, to1)) = packed_adjacency n et ef;
  in
    core n st0 to0 oi st1 to1 ii ef et (map (snd o snd) cs) ord
  end;

fun p vs = Set vs;

fun vol mass xs = sum_list monoid_add_nat (map (nth mass) xs);

fun t mass vs = vol mass vs;

fun map_option f NONE = NONE
  | map_option f (SOME x2) = SOME (f x2);

fun sup_set A_ (Coset xs) a = Coset (filter (fn x => not (member A_ x a)) xs)
  | sup_set A_ (Set xs) a = fold (insert A_) xs a;

fun hcnt pts d h j = size_list (upto (hrad d h j) pts);

fun mask_integer n =
  IntInf.- (power power_integer (2 : IntInf.int) n, (1 : IntInf.int));

fun mask_int n = Int_of_integer (mask_integer n);

fun and_integer k l =
  (if ((k : IntInf.int) = (0 : IntInf.int)) orelse
        ((l : IntInf.int) = (0 : IntInf.int))
    then (0 : IntInf.int)
    else (if ((k : IntInf.int) = (~1 : IntInf.int)) then l
           else (if ((l : IntInf.int) = (~1 : IntInf.int)) then k
                  else IntInf.+ (IntInf.* (modulo_integer k
     (2 : IntInf.int), modulo_integer l
                         (2 : IntInf.int)), IntInf.* ((2 : IntInf.int), and_integer
                                  (divide_integer k (2 : IntInf.int))
                                  (divide_integer l (2 : IntInf.int)))))));

fun and_int (Int_of_integer k) (Int_of_integer l) =
  Int_of_integer (and_integer k l);

fun decode_heap n st to raw t p h =
  let
    val sh = minus_nat (suc (bits n)) h;
    val a = power power_int (Int_of_integer (2 : IntInf.int)) sh;
  in
    map_option
      (fn (lab, (_, _)) =>
        map (fn v =>
              let
                val q =
                  divide_inta
                    (minus_inta (plus_inta (nth lab v) (p v)) (p zero_nata)) a;
              in
                minus_inta q
                  (and_int (minus_inta q (minus_inta (t v) (t zero_nata)))
                    (mask_int h))
              end)
          (upt zero_nata n))
      (drun n st to (map (times_inta a) raw) (map p (upt zero_nata n)))
  end;

fun col children =
  maps (fn j => replicate (size_list (cvs children j)) j)
    (upt zero_nata (m children));

fun cys children j = snd (nth children j);

fun total_shift children =
  sum_list monoid_add_int
    (map (fn j =>
           plus_inta
             (times_inta (Int_of_integer (2 : IntInf.int))
               (int_of_nat (size_list (cvs children j))))
             (Int_of_integer (2 : IntInf.int)))
      (upt zero_nata (m children)));

fun uminus_int k = Int_of_integer (IntInf.~ (integer_of_int k));

fun floor vs =
  times_inta (uminus_int (Int_of_integer (2 : IntInf.int))) (int_of_nat (n vs));

fun low vs children = minus_inta (floor vs) (total_shift children);

fun nbk vs children = nat (minus_inta one_inta (low vs children));

fun shift children j =
  sum_list monoid_add_int
    (map (fn ja =>
           plus_inta
             (times_inta (Int_of_integer (2 : IntInf.int))
               (int_of_nat (size_list (cvs children ja))))
             (Int_of_integer (2 : IntInf.int)))
      (upt zero_nata (suc j)));

fun off children =
  maps (fn j => map (plus_inta (shift children j)) (cys children j))
    (upt zero_nata (m children));

fun take_bit_integer n k =
  modulo_integer k (power power_integer (2 : IntInf.int) n);

fun take_bit_int n (Int_of_integer k) = Int_of_integer (take_bit_integer n k);

fun trim_bits h z =
  (if equal_nata h zero_nata then (zero_nata, one_nata)
    else (if dvd (equal_int, semidom_modulo_int)
               (power power_int (Int_of_integer (2 : IntInf.int))
                 (suc (minus_nat h one_nata)))
               z
           then (suc (minus_nat h one_nata), one_nata)
           else let
                  val (b, c) = trim_bits (minus_nat h one_nata) z;
                in
                  (b, suc c)
                end));

fun residue_scan b h [] seen t = (h, t)
  | residue_scan b h ((u, (v, z)) :: es) seen t =
    (if equal_nata h zero_nata then (zero_nata, t)
      else let
             val seena = fun_upd equal_nat seen u true;
           in
             (if seena v
               then residue_scan b
                      (fst (trim_bits h (minus_inta (plus_inta z (t u)) (t v))))
                      es seena t
               else residue_scan b h es (fun_upd equal_nat seena v true)
                      (fun_upd equal_nat t v
                        (take_bit_int b (plus_inta z (t u)))))
           end);

fun memberb vs w = membera equal_nat vs w;

fun region_edges st to vs u =
  filter (fn e => memberb vs (nth to e)) (out_edges st (nth vs u));

fun copies index children u =
  map_filter
    (fn x =>
      (if equal_nata (nth (orig index children) x) u
        then SOME (nth (col children) x, x) else NONE))
    (upt zero_nata (k index children));

fun target index children v c =
  let
    val hs = filter (fn (ca, _) => less_eq_nat ca c) (copies index children v);
  in
    (if null hs then NONE else SOME (snd (last hs)))
  end;

fun arcs_of st to eid cst vs index children from =
  maps (fn e =>
         (case target index children (nth index (nth to e))
                 (nth (col children) from)
           of NONE => []
           | SOME t =>
             [(t, minus_inta
                    (plus_inta (nth cst (nth eid e)) (nth (off children) from))
                    (nth (off children) t))]))
    (region_edges st to vs (nth (orig index children) from));

fun down st to eid cst vs index children =
  map (arcs_of st to eid cst vs index children)
    (upt zero_nata (k index children));

fun dispatch_pass GMore neg done more = more ()
  | dispatch_pass (GDone xs) neg done more = done xs
  | dispatch_pass GNeg neg done more = neg ();

fun light_at mass pts d s l t j =
  less_nat zero_nata j andalso
    less_eq_nat
      (minus_nat (sz mass pts d s j) (sz mass pts d s (minus_nat j one_nata)))
      (fraction (sz mass pts d s (minus_nat j one_nata))
        (minus_nat
          (bits (divide_nat t (sz mass pts d s (minus_nat j one_nata))))
          one_nata)
        (times_nata (nat_of_integer (24 : IntInf.int)) l));

fun lsearch mass pts inc d s l t j =
  (if less_nat s j then Faila
    else (if inc_le inc (rad d s j) then Unfinished
           else (if light_at mass pts d s l t j
                  then Light (cnt pts d s (minus_nat j one_nata), cnt pts d s j)
                  else (if less_eq_nat
                             (divide_nat
                               (plus_nata t (nat_of_integer (7 : IntInf.int)))
                               (nat_of_integer (8 : IntInf.int)))
                             (sz mass pts d s j)
                         then Heavy
                         else lsearch mass pts inc d s l t (suc j)))));

fun sst st0 st1 s = (if equal_nata s zero_nata then st0 else st1);

fun sto to0 to1 s = (if equal_nata s zero_nata then to0 else to1);

fun edges st to eid cst vs index =
  maps (fn u =>
         map (fn e => (u, (nth index (nth to e), nth cst (nth eid e))))
           (region_edges st to vs u))
    (upt zero_nata (n vs));

fun equal_list A_ [] (x21 :: x22) = false
  | equal_list A_ (x21 :: x22) [] = false
  | equal_list A_ (x21 :: x22) (y21 :: y22) =
    eq A_ x21 y21 andalso equal_list A_ x22 y22
  | equal_list A_ [] [] = true;

fun closure st to eid cst vs index children labels =
  let
    val key0 =
      map (fn i =>
            minus_inta (nth labels (nth (orig index children) i))
              (nth (off children) i))
        (upt zero_nata (k index children));
  in
    (case druna (k index children) (down st to eid cst vs index children) key0
            (low vs children) (nbk vs children)
      of NONE => labels
      | SOME (key, (_, _)) =>
        map (fn u =>
              fold ((fn i => fn acc =>
                      min ord_int acc
                        (plus_inta (nth key i) (nth (off children) i))) o
                     snd)
                (copies index children u) (nth labels u))
          (upt zero_nata (n vs)))
  end;

fun sweep st to eid cst vs index labels =
  fold (fn (u, (v, w)) => fn nx =>
         list_update nx v (min ord_int (nth nx v) (plus_inta (nth labels u) w)))
    (edges st to eid cst vs index) labels;

fun rounds_from st to eid cst vs index children k labels =
  (if equal_nata k zero_nata then NegCycle
    else let
           val l1 = closure st to eid cst vs index children labels;
         in
           (if not (all_interval_nat
                     (not o (fn u => less_int (nth l1 u) (floor vs))) zero_nata
                     (n vs))
             then NegCycle
             else let
                    val l2 = sweep st to eid cst vs index l1;
                  in
                    (if not (all_interval_nat
                              (not o (fn u => less_int (nth l2 u) (floor vs)))
                              zero_nata (n vs))
                      then NegCycle
                      else (if equal_list equal_int l2 l1 then Return l1
                             else rounds_from st to eid cst vs index children
                                    (minus_nat k one_nata) l2))
                  end)
         end);

fun merge st to eid cst vs index children bound =
  rounds_from st to eid cst vs index children
    (suc (min ord_nat bound (minus_nat (n vs) one_nata)))
    (replicate (n vs) zero_inta);

fun negative w =
  fold (fn x => fn a => max ord_nat a (nat (uminus_int x))) w zero_nata;

fun state0 n =
  (replicate n zero_nata,
    (replicate n zero_inta, (replicate n zero_nata, zero_nata)));

fun shifta n = plus_nata (bits n) one_nata;

fun scales n w =
  (if equal_nata (negative w) zero_nata then zero_nata
    else plus_nata (bits (negative w)) (shifta n));

fun gs_steps to0 eid0 cst vs ix ((i, e) :: ps) (lab, ch) =
  let
    val v = nth to0 e;
  in
    (if not (membera equal_nat vs v)
      then gs_steps to0 eid0 cst vs ix ps (lab, ch)
      else let
             val nx = plus_inta (nth lab i) (nth cst (nth eid0 e));
             val t = nth ix v;
           in
             (if less_int nx (nth lab t)
               then (if less_int nx
                          (times_inta
                            (uminus_int (Int_of_integer (2 : IntInf.int)))
                            (int_of_nat (size_list vs)))
                      then NONE
                      else gs_steps to0 eid0 cst vs ix ps
                             (list_update lab t nx, true))
               else gs_steps to0 eid0 cst vs ix ps (lab, ch))
           end)
  end
  | gs_steps to0 eid0 cst vs ix [] s = SOME s;

fun gs_edges st0 vs =
  maps (fn i => map (fn a => (i, a)) (out_edges st0 (nth vs i)))
    (upt zero_nata (size_list vs));

fun gpass st0 to0 eid0 cst vs ix lab =
  gs_steps to0 eid0 cst vs ix (gs_edges st0 vs) (lab, false);

fun gs_loop st0 to0 eid0 cst vs ix k lab =
  (if equal_nata k zero_nata then GMore
    else (case gpass st0 to0 eid0 cst vs ix lab of NONE => GNeg
           | SOME (laba, true) =>
             gs_loop st0 to0 eid0 cst vs ix (minus_nat k one_nata) laba
           | SOME (laba, false) => GDone laba));

fun region vs ix =
  fold (fn i => fn a => list_update a (nth vs i) i)
    (upt zero_nata (size_list vs)) ix;

fun light_cover vs s b pads =
  let
    val cover =
      map (fn p => (p, false))
        (pads @ [filter (fn v => not (member equal_nat v b)) vs]);
  in
    (if equal_nata s one_nata then rev cover else cover)
  end;

fun renew n marks e =
  (if equal_nata e
        (minus_nat
          (power power_nat (nat_of_integer (2 : IntInf.int))
            (nat_of_integer (63 : IntInf.int)))
          one_nata)
    then (replicate n zero_nata, one_nata) else (marks, suc e));

fun seid eid0 eid1 s = (if equal_nata s zero_nata then eid0 else eid1);

fun ball n st0 to0 eid0 st1 to1 eid1 cst mass s ok cap budget c m =
  let
    val (lab, (seen, be)) = m;
    val (seen1, t) = renew n seen be;
  in
    (case brun (sst st0 st1 s) (sto to0 to1 s) (seid eid0 eid1 s) cst ok mass
            cap t
            (list_update lab c zero_inta,
              (list_update seen1 c t, ([(zero_inta, c)], ([], (budget, NONE)))))
      of NONE => ((lab, (seen1, t)), ([], NONE))
      | SOME (laba, (seena, (_, (pts, (_, inc))))) =>
        ((laba, (seena, t)), (pts, inc)))
  end;

fun hsearch mass pts d h t j =
  (if less_nat h j then NONE
    else (if less_eq_nat
               (minus_nat (hsz mass pts d h j)
                 (hsz mass pts d h (minus_nat j one_nata)))
               (divide_nat t h)
           then SOME (hcnt pts d h (minus_nat j one_nata), hcnt pts d h j)
           else hsearch mass pts d h t (suc j)));

fun heavy_cover n st0 to0 eid0 st1 to1 eid1 cst mass l vs d c m =
  let
    val (ma, (pso, _)) =
      ball n st0 to0 eid0 st1 to1 eid1 cst mass zero_nata
        (fn u => member equal_nat u (p vs))
        (int_of_nat (divide_nat d (nat_of_integer (32 : IntInf.int))))
        (t mass vs) c m;
  in
    (case hsearch mass pso d (times_nata (nat_of_integer (384 : IntInf.int)) l)
            (t mass vs) one_nata
      of NONE => (NONE, ma)
      | SOME (oc, opa) =>
        let
          val (mb, (psi, _)) =
            ball n st0 to0 eid0 st1 to1 eid1 cst mass one_nata
              (fn u => member equal_nat u (p vs))
              (int_of_nat (divide_nat d (nat_of_integer (32 : IntInf.int))))
              (t mass vs) c ma;
        in
          (case hsearch mass psi d
                  (times_nata (nat_of_integer (384 : IntInf.int)) l) (t mass vs)
                  one_nata
            of NONE => (NONE, mb)
            | SOME (ic, ip) =>
              let
                val ocv = map snd (take oc pso);
                val opv = map snd (take opa pso);
                val icv = map snd (take ic psi);
                val ipv = map snd (take ip psi);
              in
                (SOME [(filter (fn v => not (membera equal_nat icv v)) opv,
                         false),
                        (filter (membera equal_nat ipv) opv, true),
                        (filter (fn v => not (membera equal_nat ocv v)) vs,
                          false)],
                  mb)
              end)
        end)
  end;

fun equal_lresult Unfinished Faila = false
  | equal_lresult Faila Unfinished = false
  | equal_lresult Heavy Faila = false
  | equal_lresult Faila Heavy = false
  | equal_lresult Heavy Unfinished = false
  | equal_lresult Unfinished Heavy = false
  | equal_lresult (Light (x11, x12)) Faila = false
  | equal_lresult Faila (Light (x11, x12)) = false
  | equal_lresult (Light (x11, x12)) Unfinished = false
  | equal_lresult Unfinished (Light (x11, x12)) = false
  | equal_lresult (Light (x11, x12)) Heavy = false
  | equal_lresult Heavy (Light (x11, x12)) = false
  | equal_lresult (Light (x11, x12)) (Light (y11, y12)) =
    equal_nata x11 y11 andalso equal_nata x12 y12
  | equal_lresult Faila Faila = true
  | equal_lresult Unfinished Unfinished = true
  | equal_lresult Heavy Heavy = true;

fun sh_light n st0 to0 eid0 st1 to1 eid1 cst mass l sa vs d s b budget c m =
  let
    val (ma, (pts, inc)) =
      ball n st0 to0 eid0 st1 to1 eid1 cst mass s
        (fn u => member equal_nat u (p vs) andalso not (member equal_nat u b))
        (int_of_nat (divide_nat d (nat_of_integer (64 : IntInf.int)))) budget c
        m;
  in
    (lsearch mass pts inc d sa l (t mass vs) zero_nata, (pts, ma))
  end;

fun try_center n st0 to0 eid0 st1 to1 eid1 cst mass l s vs d f h0 h1 b c b0 b1 m
  = (if equal_nata f zero_nata then (Stuck, m)
      else let
             val (r0, (p0, ma)) =
               (if h0 then (Heavy, ([], m))
                 else sh_light n st0 to0 eid0 st1 to1 eid1 cst mass l s vs d
                        zero_nata b0 b c m);
           in
             (case r0
               of Light (cn, pn) =>
                 (Accept
                    (zero_nata, map snd (take cn p0), map snd (take pn p0)),
                   ma)
               | Heavy =>
                 let
                   val (r1, (p1, mb)) =
                     (if h1 then (Heavy, ([], ma))
                       else sh_light n st0 to0 eid0 st1 to1 eid1 cst mass l s vs
                              d one_nata b1 b c ma);
                 in
                   (case r1
                     of Light (cn, pn) =>
                       (Accept
                          (one_nata, map snd (take cn p1),
                            map snd (take pn p1)),
                         mb)
                     | Heavy =>
                       (if (h0 orelse equal_lresult r0 Heavy) andalso
                             (h1 orelse equal_lresult r1 Heavy)
                         then (BothHeavy, mb)
                         else try_center n st0 to0 eid0 st1 to1 eid1 cst mass l
                                s vs d (minus_nat f one_nata)
                                (h0 orelse equal_lresult r0 Heavy)
                                (h1 orelse equal_lresult r1 Heavy)
                                (min ord_nat
                                  (times_nata (nat_of_integer (2 : IntInf.int))
                                    b)
                                  (t mass vs))
                                c b0 b1 mb)
                     | Unfinished =>
                       (if (h0 orelse equal_lresult r0 Heavy) andalso
                             (h1 orelse equal_lresult r1 Heavy)
                         then (BothHeavy, mb)
                         else try_center n st0 to0 eid0 st1 to1 eid1 cst mass l
                                s vs d (minus_nat f one_nata)
                                (h0 orelse equal_lresult r0 Heavy)
                                (h1 orelse equal_lresult r1 Heavy)
                                (min ord_nat
                                  (times_nata (nat_of_integer (2 : IntInf.int))
                                    b)
                                  (t mass vs))
                                c b0 b1 mb)
                     | Faila => (Stuck, mb))
                 end
               | Unfinished =>
                 let
                   val (r1, (p1, mb)) =
                     (if h1 then (Heavy, ([], ma))
                       else sh_light n st0 to0 eid0 st1 to1 eid1 cst mass l s vs
                              d one_nata b1 b c ma);
                 in
                   (case r1
                     of Light (cn, pn) =>
                       (Accept
                          (one_nata, map snd (take cn p1),
                            map snd (take pn p1)),
                         mb)
                     | Heavy =>
                       (if (h0 orelse equal_lresult r0 Heavy) andalso
                             (h1 orelse equal_lresult r1 Heavy)
                         then (BothHeavy, mb)
                         else try_center n st0 to0 eid0 st1 to1 eid1 cst mass l
                                s vs d (minus_nat f one_nata)
                                (h0 orelse equal_lresult r0 Heavy)
                                (h1 orelse equal_lresult r1 Heavy)
                                (min ord_nat
                                  (times_nata (nat_of_integer (2 : IntInf.int))
                                    b)
                                  (t mass vs))
                                c b0 b1 mb)
                     | Unfinished =>
                       (if (h0 orelse equal_lresult r0 Heavy) andalso
                             (h1 orelse equal_lresult r1 Heavy)
                         then (BothHeavy, mb)
                         else try_center n st0 to0 eid0 st1 to1 eid1 cst mass l
                                s vs d (minus_nat f one_nata)
                                (h0 orelse equal_lresult r0 Heavy)
                                (h1 orelse equal_lresult r1 Heavy)
                                (min ord_nat
                                  (times_nata (nat_of_integer (2 : IntInf.int))
                                    b)
                                  (t mass vs))
                                c b0 b1 mb)
                     | Faila => (Stuck, mb))
                 end
               | Faila => (Stuck, ma))
           end);

fun split_loop n st0 to0 eid0 st1 to1 eid1 cst mass l s vs d (c :: cs)
  (b0, (b1, (r0, (r1, (p0, p1))))) m =
  (if member equal_nat c b0 orelse member equal_nat c b1
    then split_loop n st0 to0 eid0 st1 to1 eid1 cst mass l s vs d cs
           (b0, (b1, (r0, (r1, (p0, p1))))) m
    else (case try_center n st0 to0 eid0 st1 to1 eid1 cst mass l s vs d
                 (plus_nata (bits (t mass vs))
                   (nat_of_integer (2 : IntInf.int)))
                 false false one_nata c b0 b1 m
           of (Accept (sa, core, pad), ma) =>
             (if equal_nata sa zero_nata
               then (if less_eq_nat
                          (divide_nat
                            (plus_nata (t mass vs)
                              (nat_of_integer (3 : IntInf.int)))
                            (nat_of_integer (4 : IntInf.int)))
                          (plus_nata r0 (vol mass core))
                      then (SOME (light_cover vs zero_nata
                                   (sup_set equal_nat b0 (Set core))
                                   (p0 @ [pad])),
                             ma)
                      else split_loop n st0 to0 eid0 st1 to1 eid1 cst mass l s
                             vs d cs
                             (sup_set equal_nat b0 (Set core),
                               (b1, (plus_nata r0 (vol mass core),
                                      (r1, (p0 @ [pad], p1)))))
                             ma)
               else (if less_eq_nat
                          (divide_nat
                            (plus_nata (t mass vs)
                              (nat_of_integer (3 : IntInf.int)))
                            (nat_of_integer (4 : IntInf.int)))
                          (plus_nata r1 (vol mass core))
                      then (SOME (light_cover vs one_nata
                                   (sup_set equal_nat b1 (Set core))
                                   (p1 @ [pad])),
                             ma)
                      else split_loop n st0 to0 eid0 st1 to1 eid1 cst mass l s
                             vs d cs
                             (b0, (sup_set equal_nat b1 (Set core),
                                    (r0, (plus_nata r1 (vol mass core),
   (p0, p1 @ [pad])))))
                             ma))
           | (BothHeavy, ma) =>
             heavy_cover n st0 to0 eid0 st1 to1 eid1 cst mass l vs d c ma
           | (Stuck, ma) => (NONE, ma)))
  | split_loop n st0 to0 eid0 st1 to1 eid1 cst mass l s vs d [] q m = (NONE, m);

fun split n st0 to0 eid0 st1 to1 eid1 cst mass l s vs d m =
  split_loop n st0 to0 eid0 st1 to1 eid1 cst mass l s vs d vs
    (bot_set, (bot_set, (zero_nata, (zero_nata, ([], []))))) m;

fun potential n st0 to0 eid0 st1 to1 eid1 cst mass l sa vs d0 s =
  let
    val (ix0, m) = s;
    val na = size_list vs;
    val d = min ord_nat d0 (times_nata (nat_of_integer (4 : IntInf.int)) na);
    val ix = region vs ix0;
  in
    dispatch_pass
      (gs_loop st0 to0 eid0 cst vs ix
        (if less_eq_nat na (nat_of_integer (16 : IntInf.int)) then na
          else nat_of_integer (2 : IntInf.int))
        (replicate na zero_inta))
      (fn _ => SOME (NegCycle, (Call (Set vs, d, []), (ix, m))))
      (fn lab => SOME (Return lab, (Call (Set vs, d, []), (ix, m))))
      (fn _ =>
        (if less_eq_nat na (nat_of_integer (16 : IntInf.int)) orelse
              less_nat d (nat_of_integer (2 : IntInf.int))
          then SOME (NegCycle, (Call (Set vs, d, []), (ix, m)))
          else (case split n st0 to0 eid0 st1 to1 eid1 cst mass l sa vs d m
                 of (NONE, _) => NONE
                 | (SOME cover, x) =>
                   bind (kids (potential n st0 to0 eid0 st1 to1 eid1 cst mass l
                                sa)
                          d cover (ix, x))
                     (fn a =>
                       (case a
                         of (KOk (chs, ts), (ix2, m2)) =>
                           let
                             val ix3 = region vs ix2;
                           in
                             SOME (merge st0 to0 eid0 cst vs ix3 chs
                                     (times_nata
                                       (nat_of_integer (128 : IntInf.int)) sa),
                                    (Call (Set vs, d, ts), (ix3, m2)))
                           end
                         | (KNeg ts, (ix2, m2)) =>
                           SOME (NegCycle,
                                  (Call (Set vs, d, ts), (ix2, m2))))))))
  end;

fun add_corr n order pr corr =
  fold (fn i => fn p =>
         list_update p (nth order i)
           (plus_inta (nth p (nth order i)) (nth corr i)))
    (upt zero_nata n) pr;

fun limit n =
  plus_inta (times_inta (Int_of_integer (4 : IntInf.int)) (int_of_nat n))
    (Int_of_integer (4 : IntInf.int));

fun sw n w =
  map (fn x =>
        times_inta x
          (power power_int (Int_of_integer (2 : IntInf.int)) (shifta n)))
    w;

fun ma w = size_list w;

fun costs n ef et w j pr =
  map (fn i =>
        min ord_int (limit n)
          (minus_inta
            (plus_inta
              (plus_inta
                (divide_inta (nth (sw n w) i)
                  (power power_int (Int_of_integer (2 : IntInf.int)) j))
                (Int_of_integer (2 : IntInf.int)))
              (nth pr (nth ef i)))
            (nth pr (nth et i))))
    (upt zero_nata (ma w));

fun mass n st0 st1 =
  map (fn v => suc (plus_nata (deg st0 v) (deg st1 v))) (upt zero_nata n);

fun l n st0 st1 =
  max ord_nat one_nata
    (bits (minus_nat (sum_list monoid_add_nat (mass n st0 st1)) one_nata));

fun s n st0 st1 = times_nata (nat_of_integer (384 : IntInf.int)) (l n st0 st1);

fun sloop n st0 to0 eid0 st1 to1 eid1 ef et w order (j :: js) pr sa =
  let
    val pr2 = map (times_inta (Int_of_integer (2 : IntInf.int))) pr;
    val c = costs n ef et w j pr2;
  in
    (if not (all_interval_nat
              (not o
                (fn i =>
                  less_int (nth c i)
                    (uminus_int (Int_of_integer (2 : IntInf.int)))))
              zero_nata (ma w))
      then (SBug, [])
      else (case potential n st0 to0 eid0 st1 to1 eid1 c (mass n st0 st1)
                   (l n st0 st1) (s n st0 st1) order
                   (times_nata (nat_of_integer (4 : IntInf.int)) n) sa
             of NONE => (SBug, [])
             | SOME (Return corr, (t, sb)) =>
               let
                 val (r, ts) =
                   sloop n st0 to0 eid0 st1 to1 eid1 ef et w order js
                     (add_corr n order pr2 corr) sb;
               in
                 (r, t :: ts)
               end
             | SOME (NegCycle, (t, _)) => (SNeg, [t])))
  end
  | sloop n st0 to0 eid0 st1 to1 eid1 ef et w order [] pr s = (SPrice pr, []);

fun corrections_at n st0 to0 eid0 st1 to1 eid1 ef et w order =
  (fn h =>
    (if less_eq_int
          (times_inta
            (power power_int (Int_of_integer (2 : IntInf.int))
              (minus_nat (shifta n) h))
            (int_of_nat (negative w)))
          (Int_of_integer (2 : IntInf.int))
      then (SPrice (replicate n zero_inta), [])
      else sloop n st0 to0 eid0 st1 to1 eid1 ef et w order
             (rev (upt h (scales n w))) (replicate n zero_inta) (state0 n)));

fun w0 to0 eid0 w =
  map (fn e => nth w (nth eid0 e)) (upt zero_nata (size_list to0));

fun fits_signed_64_bits value =
  less_eq_int
    (uminus_int
      (power power_int (Int_of_integer (2 : IntInf.int))
        (nat_of_integer (63 : IntInf.int))))
    value andalso
    less_eq_int value
      (minus_inta
        (power power_int (Int_of_integer (2 : IntInf.int))
          (nat_of_integer (63 : IntInf.int)))
        one_inta);

fun finish_labels xs =
  (if list_all fits_signed_64_bits xs then Distances (map SOME xs)
    else Overflow);

fun solve_at n st0 to0 eid0 st1 to1 eid1 ef et w order =
  (fn h => fn t =>
    (case fst (corrections_at n st0 to0 eid0 st1 to1 eid1 ef et w order h)
      of SNeg => SOME Negative_Cycle
      | SPrice pr =>
        map_option finish_labels
          (decode_heap n st0 to0 (w0 to0 eid0 w) t (nth pr) h)
      | SBug => NONE));

fun row_certificate b h es =
  residue_scan b h es (fn v => equal_nata v zero_nata) (fn _ => zero_inta);

fun residue_core n st to ids rst rto rids ef et w ord =
  let
    val h = suc (bits n);
    val (a, b) = row_certificate h h (arcs n st to (w0 to ids w));
  in
    solve_at n st to ids rst rto rids ef et w ord a b
  end;

fun restore n names =
  (fn a =>
    (case a of Negative_Cycle => Negative_Cycle | Overflow => Overflow
      | Distances ds =>
        Distances
          (map (fn v =>
                 bind (map_of equal_nat
                        (zip names (upt zero_nata (size_list names))) v)
                   (nth ds))
            (upt zero_nata n))));

fun weights_between es u v =
  Set (map_filter
        (fn x =>
          (if equal_nata (fst x) u andalso equal_nata (fst (snd x)) v
            then SOME ((snd o snd) x) else NONE))
        es);

fun mina A_ (Set (x :: xs)) =
  fold (min ((ord_preorder o preorder_order o order_linorder) A_)) xs x;

fun records es =
  (fn ns =>
    maps (fn i =>
           map (fn v =>
                 (i, (compact_id equal_nat ns v,
                       mina linorder_int (weights_between es (nth ns i) v))))
             (rev (remdups equal_nat (rev (heads es (nth ns i))))))
      (upt zero_nata (size_list ns)));

fun solve_compacted_with es source =
  (fn core =>
    (case dfs es source of NONE => NONE
      | SOME (_, (seen, ord)) =>
        let
          val ns = rev seen;
          val cs = records es ns;
        in
          map_option (fn a => (ns, a))
            (compact_run_with core (size_list ns) cs
              (map (compact_id equal_nat ns) ord))
        end));

fun residue_solve n es source =
  map_option (fn (a, b) => restore n a b)
    (solve_compacted_with es source residue_core);

fun residue_sssp n es src =
  (if less_nat src n andalso
        (less_nat (suc (size_list es))
           (power power_nat (nat_of_integer (2 : IntInf.int))
             (nat_of_integer (62 : IntInf.int))) andalso
          list_all
            (fn (u, (v, w)) =>
              less_nat u n andalso (less_nat v n andalso fits_signed_64_bits w))
            es)
    then residue_solve n es src else NONE);

fun direct_residue n st to raw =
  let
    val h = suc (bits n);
    val (ha, t) = row_certificate h h (arcs n st to raw);
    val a = power power_int (Int_of_integer (2 : IntInf.int)) (minus_nat h ha);
  in
    (if list_all
          (fn x =>
            less_eq_int zero_inta
              (plus_inta (times_inta a x) (Int_of_integer (2 : IntInf.int))))
          raw
      then decode_heap n st to raw t (fn _ => zero_inta) ha else NONE)
  end;

end; (*struct Residue_SSSP*)
