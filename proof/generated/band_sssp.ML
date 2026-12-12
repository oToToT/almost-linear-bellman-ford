structure Band_SSSP : sig
  datatype int = Int_of_integer of IntInf.int
  val integer_of_int : int -> IntInf.int
  type nat
  datatype shortest_path_result = Negative_Cycle | Overflow |
    Distances of (int option) list
  val nat_of_integer : IntInf.int -> nat
  val band_public :
    nat -> (nat * (nat * int)) list -> nat -> shortest_path_result option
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

val semigroup_add_nat = {plus_semigroup_add = plus_nat} : nat semigroup_add;

val numeral_nat =
  {one_numeral = one_nat, semigroup_add_numeral = semigroup_add_nat} :
  nat numeral;

fun times_nata m n = Nat (IntInf.* (integer_of_nat m, integer_of_nat n));

val times_nat = {times = times_nata} : nat times;

val power_nat = {one_power = one_nat, times_power = times_nat} : nat power;

fun less_eq_nat m n = IntInf.<= (integer_of_nat m, integer_of_nat n);

fun less_nat m n = IntInf.< (integer_of_nat m, integer_of_nat n);

val ord_nat = {less_eq = less_eq_nat, less = less_nat} : nat ord;

val preorder_nat = {ord_preorder = ord_nat} : nat preorder;

val order_nat = {preorder_order = preorder_nat} : nat order;

val monoid_add_nat =
  {semigroup_add_monoid_add = semigroup_add_nat, zero_monoid_add = zero_nat} :
  nat monoid_add;

val linorder_nat = {order_linorder = order_nat} : nat linorder;

val ab_semigroup_add_nat = {semigroup_add_ab_semigroup_add = semigroup_add_nat}
  : nat ab_semigroup_add;

val comm_monoid_add_nat =
  {ab_semigroup_add_comm_monoid_add = ab_semigroup_add_nat,
    monoid_add_comm_monoid_add = monoid_add_nat}
  : nat comm_monoid_add;

fun eq A_ a b = equal A_ a b;

fun equal_lista A_ [] (x21 :: x22) = false
  | equal_lista A_ (x21 :: x22) [] = false
  | equal_lista A_ (x21 :: x22) (y21 :: y22) =
    eq A_ x21 y21 andalso equal_lista A_ x22 y22
  | equal_lista A_ [] [] = true;

fun equal_list A_ = {equal = equal_lista A_} : ('a list) equal;

fun equal_optiona A_ NONE (SOME x2) = false
  | equal_optiona A_ (SOME x2) NONE = false
  | equal_optiona A_ (SOME x2) (SOME y2) = eq A_ x2 y2
  | equal_optiona A_ NONE NONE = true;

fun equal_option A_ = {equal = equal_optiona A_} : ('a option) equal;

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

datatype dfs_event = Discover of nat | Finish of nat;

datatype mresult = Return of int list | NegCycle;

datatype 'a call = Call of 'a set * nat * 'a call list;

datatype 'a band_side = Side_More | Side_Heavy |
  Side_Light of 'a set * 'a set * 'a set;

datatype 'a band_cover = Band_Center of 'a |
  Band_Side of bool * ('a set * ('a set * 'a set)) list * 'a set;

datatype 'a band_trial = Band_Heavy |
  Band_Cut of bool * 'a set * 'a set * 'a set;

datatype band_node =
  Band_Node of
    nat set * (nat set * nat) list * nat * nat * (nat option * nat set) list *
      nat * nat;

datatype band_choice = Heavy_Block of nat | Light_Cut of nat * nat;

datatype shortest_path_result = Negative_Cycle | Overflow |
  Distances of (int option) list;

datatype gres = GNeg | GDone of int list | GMore;

fun id x = (fn xa => xa) x;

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

fun find uu [] = NONE
  | find p (x :: xs) = (if p x then SOME x else find p xs);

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

fun remove A_ x (Coset xs) = Coset (inserta A_ x xs)
  | remove A_ x (Set xs) = Set (removeAll A_ x xs);

fun fun_upd A_ f a b = (fn x => (if eq A_ x a then b else f x));

fun concat xss = foldr (fn a => fn b => a @ b) xss [];

fun filter p [] = []
  | filter p (x :: xs) = (if p x then x :: filter p xs else filter p xs);

fun bind NONE f = NONE
  | bind (SOME x) f = f x;

fun butlast [] = []
  | butlast (x :: xs) = (if null xs then [] else x :: butlast xs);

fun hd (x21 :: x22) = x21;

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

fun card A_ (Set xs) = size_list (remdups A_ xs);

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

fun find_index uu [] = zero_nata
  | find_index p (x :: xs) =
    (if p x then zero_nata else plus_nata (find_index p xs) one_nata);

fun index A_ xs = (fn a => find_index (fn x => eq A_ x a) xs);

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

fun min A_ a b = (if less_eq A_ a b then a else b);

fun squeeze [] = []
  | squeeze [x] = [zero_inta]
  | squeeze (x :: y :: xs) =
    minus_inta (hd (squeeze (y :: xs)))
      (min ord_int (Int_of_integer (2 : IntInf.int)) (minus_inta y x)) ::
      squeeze (y :: xs);

fun bits x =
  (if equal_nata x zero_nata then zero_nata
    else suc (bits (divide_nat x (nat_of_integer (2 : IntInf.int)))));

fun band_bits v =
  suc (divide_nat (minus_nat (bits (minus_nat (bits v) one_nata)) one_nata)
        (nat_of_integer (8 : IntInf.int)));

fun deficit t x = minus_nat (bits (divide_nat t x)) one_nata;

fun equal_bool p true = p
  | equal_bool p false = not p
  | equal_bool true p = p
  | equal_bool false p = not p;

fun join_cut out x (Band_Side (side, xs, r)) =
  Band_Side (side, (if equal_bool out side then x :: xs else xs), r)
  | join_cut out x (Band_Center s) = Band_Center s;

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

fun done_labels (Return ys) = SOME ys
  | done_labels NegCycle = NONE;

fun block_of z = (case z of Heavy_Block k => k | Light_Cut (k, _) => k);

fun dy_block l t g s k =
  less_eq_nat
    (minus_nat
      (s (times_nata (times_nata (nat_of_integer (4 : IntInf.int)) g) (suc k)))
      (s (times_nata (times_nata (nat_of_integer (4 : IntInf.int)) g) k)))
    (divide_nat
      (times_nata
        (s (times_nata (times_nata (nat_of_integer (4 : IntInf.int)) g) k))
        (times_nata
          (deficit t
            (s (times_nata (times_nata (nat_of_integer (4 : IntInf.int)) g)
                 (suc k))))
          g))
      (times_nata (nat_of_integer (12 : IntInf.int)) l));

fun dy_shell l t s i =
  less_eq_nat (minus_nat (s (suc i)) (s i))
    (divide_nat (times_nata (s i) (deficit t (s i)))
      (times_nata (nat_of_integer (24 : IntInf.int)) l));

fun side_kids true xs r = map (fst o snd) xs @ [r]
  | side_kids false xs r = r :: rev (map (fst o snd) xs);

fun map_option f NONE = NONE
  | map_option f (SOME x2) = SOME (f x2);

fun side_outs out [] r = [(SOME zero_nata, r)]
  | side_outs true (x :: xs) r =
    (SOME zero_nata, fst x) ::
      (NONE, snd (snd x)) ::
        map (fn (q, a) => (map_option suc q, a)) (side_outs true xs r)
  | side_outs false (x :: xs) r =
    side_outs false xs r @
      [(NONE, snd (snd x)), (SOME (suc (size_list xs)), fst x)];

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

fun block_end g z =
  times_nata (times_nata (nat_of_integer (4 : IntInf.int)) g)
    (suc (block_of z));

fun band_cut_test l t g s i =
  dy_shell l t s i andalso
    less_eq_nat (minus_nat (s (plus_nata i g)) (s (minus_nat i g)))
      (divide_nat (times_nata (s i) (times_nata (deficit t (s i)) g))
        (times_nata (nat_of_integer (12 : IntInf.int)) l));

fun choose_band l t g s n =
  bind (find (fn k =>
               less_eq_nat
                 (divide_nat (plus_nata t (nat_of_integer (7 : IntInf.int)))
                   (nat_of_integer (8 : IntInf.int)))
                 (s (times_nata (times_nata (nat_of_integer (4 : IntInf.int)) g)
                      (suc k))) orelse
                 dy_block l t g s k)
         (upt zero_nata n))
    (fn k =>
      (if less_eq_nat
            (divide_nat (plus_nata t (nat_of_integer (7 : IntInf.int)))
              (nat_of_integer (8 : IntInf.int)))
            (s (times_nata (times_nata (nat_of_integer (4 : IntInf.int)) g)
                 (suc k)))
        then SOME (Heavy_Block k)
        else map_option (fn a => Light_Cut (k, a))
               (find (band_cut_test l t g s)
                 (upt (plus_nata
                        (times_nata
                          (times_nata (nat_of_integer (4 : IntInf.int)) g) k)
                        g)
                   (plus_nata
                     (times_nata
                       (times_nata (nat_of_integer (4 : IntInf.int)) g) k)
                     (times_nata (nat_of_integer (3 : IntInf.int)) g))))));

fun prefix_weight mass ps r = vol_pts mass (upto (int_of_nat r) ps);

fun minus_set A_ a (Coset xs) = Set (filter (fn x => member A_ x a) xs)
  | minus_set A_ a (Set xs) = fold (remove A_) xs a;

val bot_set : 'a set = Set [];

fun prefix_ball ps r = Set (map snd (upto (int_of_nat r) ps));

fun prefix_band ps r w =
  minus_set equal_nat (prefix_ball ps (plus_nata r w))
    (if less_eq_nat w r then prefix_ball ps (minus_nat r w) else bot_set);

fun read_band mass l g n rad w t ps inc =
  (case choose_band l t g (fn i => prefix_weight mass ps (rad i)) n
    of NONE => Side_More
    | SOME z =>
      (if inc_le inc (int_of_nat (rad (block_end g z))) then Side_More
        else (case z of Heavy_Block _ => Side_Heavy
               | Light_Cut (_, i) =>
                 Side_Light
                   (prefix_ball ps (rad i), prefix_ball ps (rad (suc i)),
                     prefix_band ps (rad i) w))));

fun power A_ a n =
  (if equal_nata n zero_nata then one (one_power A_)
    else times (times_power A_) a (power A_ a (minus_nat n one_nata)));

fun band_levels v =
  power power_nat
    (power power_nat (nat_of_integer (2 : IntInf.int)) (band_bits v))
    (nat_of_integer (8 : IntInf.int));

fun all_interval_nat p i j =
  less_eq_nat j i orelse p i andalso all_interval_nat p (suc i) j;

fun edge_row A_ keys u =
  filter (fn i => eq A_ (nth keys i) u) (upt zero_nata (size_list keys));

fun edge_rows n keys = map (edge_row equal_nat keys) (upt zero_nata n);

fun row_ids n a out =
  concat (edge_rows n (if out then map fst a else map (fst o snd) a));

fun offsets rows =
  map (fn i => size_list (concat (take i rows)))
    (upt zero_nata (suc (size_list rows)));

fun band_early (Side_Light (a, b, n)) z = SOME (Band_Cut (true, a, b, n))
  | band_early Side_Heavy Side_Heavy = SOME Band_Heavy
  | band_early Side_Heavy (Side_Light (a, b, n)) =
    SOME (Band_Cut (false, a, b, n))
  | band_early Side_More (Side_Light (a, b, n)) =
    SOME (Band_Cut (false, a, b, n))
  | band_early Side_More Side_More = NONE
  | band_early Side_More Side_Heavy = NONE
  | band_early Side_Heavy Side_More = NONE;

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

fun blen eid cst = (fn e => max ord_int zero_inta (nth cst (nth eid e)));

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

fun erase_weights a = map (fn (u, (v, _)) => (u, (v, zero_inta))) a;

fun least_weight A_ B_ C_ a u v =
  mina C_
    (Set (map_filter
           (fn x =>
             (if let
                   val (xa, (y, _)) = x;
                 in
                   eq A_ xa u andalso eq B_ y v
                 end
               then SOME ((snd o snd) x) else NONE))
           a));

fun weighted_records a ns =
  map (fn (i, (j, _)) =>
        (i, (j, least_weight equal_nat equal_nat linorder_int a (nth ns i)
                  (nth ns j))))
    (records (erase_weights a) ns);

fun valid_unbounded_input vertex_count arcs source =
  less_nat source vertex_count andalso
    list_all
      (fn (tail, (head, _)) =>
        less_nat tail vertex_count andalso less_nat head vertex_count)
      arcs;

fun solve_reachable solver vertex_count edges source =
  (if valid_unbounded_input vertex_count edges source
    then (case dfs (erase_weights edges) source of NONE => NONE
           | SOME (_, (seen, _)) =>
             let
               val vertices = rev seen;
               val compact = weighted_records edges vertices;
               val cost =
                 (fn i => fn j =>
                   least_weight equal_nat equal_nat linorder_int edges
                     (nth vertices i) (nth vertices j));
             in
               map_option (restore vertex_count vertices)
                 (solver compact (size_list vertices) cost)
             end)
    else NONE);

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

fun scan_bits h [] = (h, zero_nata)
  | scan_bits h (z :: zs) = let
                              val (b, c) = trim_bits h z;
                              val (q, k) = scan_bits b zs;
                            in
                              (q, plus_nata c k)
                            end;

fun saved es n t =
  fst (scan_bits (suc (bits n))
        (map (fn (u, (v, z)) => minus_inta (plus_inta z (t u)) (t v)) es));

fun capped A_ v w saved_bits =
  (fn j => fn p => fn u => fn va =>
    min ord_int
      (plus_inta
        (times_inta (Int_of_integer (4 : IntInf.int)) (int_of_nat (card A_ v)))
        (Int_of_integer (4 : IntInf.int)))
      (minus_inta
        (plus_inta
          (plus_inta
            (divide_inta
              (times_inta (w u va)
                (power power_int (Int_of_integer (2 : IntInf.int))
                  (minus_nat (suc (bits (card A_ v))) saved_bits)))
              (power power_int (Int_of_integer (2 : IntInf.int)) j))
            (Int_of_integer (2 : IntInf.int)))
          (times_inta (Int_of_integer (2 : IntInf.int)) (p u)))
        (times_inta (Int_of_integer (2 : IntInf.int)) (p va))));

fun numeral A_ (Bit1 n) =
  let
    val m = numeral A_ n;
  in
    plus ((plus_semigroup_add o semigroup_add_numeral) A_)
      (plus ((plus_semigroup_add o semigroup_add_numeral) A_) m m)
      (one (one_numeral A_))
  end
  | numeral A_ (Bit0 n) =
    let
      val m = numeral A_ n;
    in
      plus ((plus_semigroup_add o semigroup_add_numeral) A_) m m
    end
  | numeral A_ One = one (one_numeral A_);

fun run_corrections (C1_, C2_) correct capped j p =
  (if equal_nata j zero_nata then (SOME p, [])
    else (case correct (capped (minus_nat j one_nata) p)
           of (NONE, t) => (NONE, [t])
           | (SOME h, t) =>
             let
               val (r, ts) =
                 run_corrections (C1_, C2_) correct capped
                   (minus_nat j one_nata)
                   (fn u =>
                     plus ((plus_semigroup_add o semigroup_add_numeral) C2_)
                       (times C1_ (numeral C2_ (Bit0 One)) (p u)) (h u));
             in
               (r, t :: ts)
             end));

fun run A_ v w saved_bits correct =
  run_corrections (times_int, numeral_int) correct (capped A_ v w saved_bits);

fun result es n wa w t correct =
  (if list_all
        (fn (_, (_, z)) =>
          less_eq_int zero_inta
            (plus_inta
              (times_inta
                (power power_int (Int_of_integer (2 : IntInf.int))
                  (minus_nat (suc (bits n)) (saved es n t)))
                z)
              (Int_of_integer (2 : IntInf.int))))
        es
    then (SOME (fn _ => zero_inta), [])
    else run equal_nat (Set (upt zero_nata n)) w (saved es n t) correct
           (plus_nata (bits wa) (minus_nat (suc (bits n)) (saved es n t)))
           (fn _ => zero_inta));

fun decode r p a g =
  (fn s => fn v => fn d =>
    plus_inta (minus_inta (r v) (r s))
      (times_inta g
        (divide_inta
          (minus_inta (divide_inta (minus_inta (plus_inta d (p v)) (p s)) a)
            (minus_inta (r v) (r s)))
          g)));

fun finish_heap n st to raw t =
  (fn p =>
    map_option
      (fn (lab, (_, _)) =>
        map (fn v =>
              decode t p
                (power power_int (Int_of_integer (2 : IntInf.int))
                  (minus_nat (suc (bits n)) (saved (arcs n st to raw) n t)))
                (power power_int (Int_of_integer (2 : IntInf.int))
                  (saved (arcs n st to raw) n t))
                zero_nata v (nth lab v))
          (upt zero_nata n))
      (drun n st to
        (map (times_inta
               (power power_int (Int_of_integer (2 : IntInf.int))
                 (minus_nat (suc (bits n)) (saved (arcs n st to raw) n t))))
          raw)
        (map p (upt zero_nata n))));

fun solve_with_correction n st to wa raw w t =
  (fn correction =>
    (case fst (result (arcs n (st true) (to true) raw) n wa w t correction)
      of NONE => SOME Negative_Cycle
      | SOME prices =>
        map_option (Distances o map SOME)
          (finish_heap n (st true) (to true) raw t prices)));

fun part B_ f pivot (x :: xs) =
  let
    val (lts, (eqs, gts)) = part B_ f pivot xs;
    val xa = f x;
  in
    (if less ((ord_preorder o preorder_order o order_linorder) B_) xa pivot
      then (x :: lts, (eqs, gts))
      else (if less ((ord_preorder o preorder_order o order_linorder) B_) pivot
                 xa
             then (lts, (eqs, x :: gts)) else (lts, (x :: eqs, gts))))
  end
  | part B_ f pivot [] = ([], ([], []));

fun sort_key B_ f xs =
  (case xs of [] => [] | [_] => xs
    | [x, y] =>
      (if less_eq ((ord_preorder o preorder_order o order_linorder) B_) (f x)
            (f y)
        then xs else [y, x])
    | _ :: _ :: _ :: _ =>
      let
        val (lts, (eqs, gts)) =
          part B_ f
            (f (nth xs
                 (divide_nat (size_list xs) (nat_of_integer (2 : IntInf.int)))))
            xs;
      in
        sort_key B_ f lts @ eqs @ sort_key B_ f gts
      end);

fun sorted_list_of_set (A1_, A2_) (Set xs) =
  sort_key A2_ (fn x => x) (remdups A1_ xs);

fun bG b =
  times_nata (nat_of_integer (16 : IntInf.int))
    (power power_nat (power power_nat (nat_of_integer (2 : IntInf.int)) b)
      (nat_of_integer (2 : IntInf.int)));

fun bH l b =
  divide_nat
    (minus_nat
      (plus_nata (times_nata (nat_of_integer (384 : IntInf.int)) l) (bG b))
      one_nata)
    (bG b);

fun hS l b =
  times_nata (times_nata (nat_of_integer (4 : IntInf.int)) (bG b)) (bH l b);

fun hvrad l d b =
  (fn i => divide_nat (times_nata d (plus_nata (hS l b) i)) (hS l b));

fun heavy_pick mass l d b =
  (fn t => fn ps =>
    let
      val s = (fn j => prefix_weight mass ps (hvrad l d b j));
    in
      (case find (fn k =>
                   less_eq_nat
                     (minus_nat
                       (s (times_nata
                            (times_nata (nat_of_integer (4 : IntInf.int))
                              (bG b))
                            (suc k)))
                       (s (times_nata
                            (times_nata (nat_of_integer (4 : IntInf.int))
                              (bG b))
                            k)))
                     (divide_nat t (bH l b)))
              (upt zero_nata (bH l b))
        of NONE => zero_nata
        | SOME k =>
          (case find (fn j =>
                       less_eq_nat (minus_nat (s (suc j)) (s j))
                         (divide_nat (divide_nat t (bH l b))
                           (times_nata (nat_of_integer (2 : IntInf.int))
                             (bG b))))
                  (upt (plus_nata
                         (times_nata
                           (times_nata (nat_of_integer (4 : IntInf.int)) (bG b))
                           k)
                         (bG b))
                    (plus_nata
                      (times_nata
                        (times_nata (nat_of_integer (4 : IntInf.int)) (bG b)) k)
                      (times_nata (nat_of_integer (3 : IntInf.int)) (bG b))))
            of NONE => zero_nata | SOME j => j))
    end);

fun sum A_ B_ g (Set xs) =
  sum_list (monoid_add_comm_monoid_add B_) (map g (remdups A_ xs));

fun vol A_ mass = sum A_ comm_monoid_add_nat mass;

fun hw l d b =
  divide_nat d (times_nata (nat_of_integer (4 : IntInf.int)) (bH l b));

fun inf_set A_ a (Coset xs) = fold (remove A_) xs a
  | inf_set A_ a (Set xs) = Set (filter (fn x => member A_ x a) xs);

fun band_heavy_node mass l da d pts b =
  (fn p => fn s =>
    let
      val ps = pts true p s;
      val qs = pts false p s;
      val t = vol equal_nat (nth mass) p;
      val i = heavy_pick mass l da b t ps;
      val j = heavy_pick mass l da b t qs;
      val oc = prefix_ball ps (hvrad l da b i);
      val opa = prefix_ball ps (hvrad l da b (suc i));
      val ic = prefix_ball qs (hvrad l da b j);
      val ip = prefix_ball qs (hvrad l da b (suc j));
    in
      Band_Node
        (p, [(minus_set equal_nat opa ic, d),
              (inf_set equal_nat opa ip,
                divide_nat d (nat_of_integer (2 : IntInf.int))),
              (minus_set equal_nat p oc, d)],
          suc (divide_nat da (hS l b)),
          times_nata (nat_of_integer (128 : IntInf.int)) (hS l b),
          [(SOME zero_nata, minus_set equal_nat oc ic),
            (NONE,
              inf_set equal_nat oc
                (prefix_band qs (hvrad l da b j) (hw l da b))),
            (SOME one_nata, inf_set equal_nat oc ic),
            (NONE, prefix_band ps (hvrad l da b i) (hw l da b)),
            (SOME (nat_of_integer (2 : IntInf.int)), minus_set equal_nat p oc)],
          hw l da b, times_nata (nat_of_integer (512 : IntInf.int)) (bH l b))
    end);

fun band_blocks l g b e =
  plus_nata
    (plus_nata (suc (divide_nat l b))
      (power power_nat (nat_of_integer (2 : IntInf.int)) e))
    (times_nata e
      (divide_nat (times_nata (nat_of_integer (12 : IntInf.int)) l) g));

fun bN l b =
  band_blocks l (bG b) b (times_nata (nat_of_integer (7 : IntInf.int)) b);

fun lw l d b =
  divide_nat d (times_nata (nat_of_integer (4 : IntInf.int)) (bN l b));

fun bS l b =
  times_nata (times_nata (nat_of_integer (4 : IntInf.int)) (bG b)) (bN l b);

fun band_collect A_ volume p trial [] u w =
  (if less_eq_nat (times_nata (nat_of_integer (4 : IntInf.int)) (volume u))
        (times_nata (nat_of_integer (3 : IntInf.int)) (volume p))
    then SOME (Band_Side (true, [], u))
    else (if less_eq_nat
               (times_nata (nat_of_integer (4 : IntInf.int)) (volume w))
               (times_nata (nat_of_integer (3 : IntInf.int)) (volume p))
           then SOME (Band_Side (false, [], w)) else NONE))
  | band_collect A_ volume p trial (s :: ss) u w =
    (if less_eq_nat (times_nata (nat_of_integer (4 : IntInf.int)) (volume u))
          (times_nata (nat_of_integer (3 : IntInf.int)) (volume p))
      then SOME (Band_Side (true, [], u))
      else (if less_eq_nat
                 (times_nata (nat_of_integer (4 : IntInf.int)) (volume w))
                 (times_nata (nat_of_integer (3 : IntInf.int)) (volume p))
             then SOME (Band_Side (false, [], w))
             else (if not (member A_ s (inf_set A_ u w))
                    then band_collect A_ volume p trial ss u w
                    else (case trial u w s of Band_Heavy => SOME (Band_Center s)
                           | Band_Cut (out, a, b, n) =>
                             map_option (join_cut out (a, (b, n)))
                               (if out
                                 then band_collect A_ volume p trial ss
(minus_set A_ u a) w
                                 else band_collect A_ volume p trial ss u
(minus_set A_ w a))))));

fun band_shape mass l da d pts b =
  (fn tr => fn p =>
    (case band_collect equal_nat (vol equal_nat (nth mass)) p (tr p)
            (sorted_list_of_set (equal_nat, linorder_nat) p) p p
      of NONE =>
        Band_Node (p, [], one_nata, zero_nata, [], zero_nata, zero_nata)
      | SOME (Band_Center a) => band_heavy_node mass l da d pts b p a
      | SOME (Band_Side (side, xs, r)) =>
        Band_Node
          (p, map (fn ba => (ba, d)) (side_kids side xs r),
            suc (divide_nat da (bS l b)),
            times_nata (nat_of_integer (128 : IntInf.int)) (bS l b),
            side_outs side xs r, lw l da b,
            times_nata (nat_of_integer (512 : IntInf.int)) (bN l b))));

fun double_until (A1_, A2_, A3_, A4_) t attempt k b =
  (if equal_nata k zero_nata then (NONE, (b, zero A2_))
    else (case attempt b
           of NONE =>
             let
               val (a, (last_budget, spent)) =
                 double_until (A1_, A2_, A3_, A4_) t attempt
                   (minus_nat k one_nata)
                   (min A4_ (times A1_ (numeral A3_ (Bit0 One)) b) t);
             in
               (a, (last_budget,
                     plus ((plus_semigroup_add o semigroup_add_numeral) A3_)
                       (times A1_ (numeral A3_ (Bit0 One)) b) spent))
             end
           | SOME r => (SOME r, (b, times A1_ (numeral A3_ (Bit0 One)) b))));

fun select_queue arrange =
  (fn (lab, (seen, (h, (pts, (bud, inc))))) =>
    (lab, (seen,
            (arrange (plus_nata (size_list h) bud) h, (pts, (bud, inc))))));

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

fun settled n st to eid cst u mass s d arrange =
  (fn b =>
    the (while_option (fn sa => not (bdone sa))
          (fn sa =>
            bstep st to eid cst (fn v => member equal_nat v u) mass
              (int_of_nat (times_nata (nat_of_integer (2 : IntInf.int)) d))
              one_nata (select_queue arrange sa))
          (list_update (replicate n zero_inta) s zero_inta,
            (list_update (replicate n zero_nata) s one_nata,
              ([(zero_inta, s)], ([], (b, NONE)))))));

fun lrad l d b = (fn i => divide_nat (times_nata d i) (bS l b));

fun side_at mass l n st to eid cst d arrange b =
  (fn p => fn out => fn u => fn s => fn bud =>
    read_band mass l (bG b) (bN l b) (lrad l d b) (lw l d b)
      (vol equal_nat (nth mass) p)
      (fst (snd (snd (snd (settled n (st out) (to out) (eid out) cst u mass s d
                            arrange bud)))))
      (snd (snd (snd (snd (snd (settled n (st out) (to out) (eid out) cst u mass
                                 s d arrange bud)))))));

fun band_run mass l n st to eid cst d arrange b =
  (fn p => fn u => fn w => fn s =>
    double_until (times_nat, zero_nat, numeral_nat, ord_nat)
      (vol equal_nat (nth mass) p)
      (fn bud =>
        band_early (side_at mass l n st to eid cst d arrange b p true u s bud)
          (side_at mass l n st to eid cst d arrange b p false w s bud))
      (suc (bits (vol equal_nat (nth mass) p))) one_nata);

fun budget_trial mass l n st to eid cst d arrange b =
  (fn p => fn u => fn w => fn s =>
    (case fst (band_run mass l n st to eid cst d arrange b p u w s)
      of NONE => Band_Heavy | SOME r => r));

fun masses n st =
  map (fn u => suc (plus_nata (deg (st true) u) (deg (st false) u)))
    (upt zero_nata n);

fun points n st to eid cst u mass s d arrange =
  fst (snd (snd (snd (the (while_option (fn sa => not (bdone sa))
                            (fn sa =>
                              bstep st to eid cst (fn v => member equal_nat v u)
                                mass
                                (int_of_nat
                                  (times_nata (nat_of_integer (2 : IntInf.int))
                                    d))
                                one_nata (select_queue arrange sa))
                            (list_update (replicate n zero_inta) s zero_inta,
                              (list_update (replicate n zero_nata) s one_nata,
                                ([(zero_inta, s)],
                                  ([], (sum equal_nat comm_monoid_add_nat
  (nth mass) u,
 NONE))))))))));

fun costs ef et =
  (fn c =>
    map (fn i => c (nth ef i) (nth et i)) (upt zero_nata (size_list ef)));

fun band_shape_at n st to eid ef et =
  (fn c => fn x => fn d =>
    band_shape (masses n st)
      (band_levels
        (sum_list monoid_add_nat (map (nth (masses n st)) (upt zero_nata n))))
      (divide_nat d (nat_of_integer (64 : IntInf.int))) d
      (fn out => fn u => fn s =>
        points n (st out) (to out) (eid out) (costs ef et c) u (masses n st) s
          (divide_nat d (nat_of_integer (64 : IntInf.int))) (fn _ => fn h => h))
      (band_bits
        (sum_list monoid_add_nat (map (nth (masses n st)) (upt zero_nata n))))
      (budget_trial (masses n st)
        (band_levels
          (sum_list monoid_add_nat (map (nth (masses n st)) (upt zero_nata n))))
        n st to eid (costs ef et c)
        (divide_nat d (nat_of_integer (64 : IntInf.int))) (fn _ => fn h => h)
        (band_bits
          (sum_list monoid_add_nat
            (map (nth (masses n st)) (upt zero_nata n)))))
      x);

fun uminus_int k = Int_of_integer (IntInf.~ (integer_of_int k));

fun region vs ix =
  fold (fn i => fn a => list_update a (nth vs i) i)
    (upt zero_nata (size_list vs)) ix;

fun cvs children j = fst (nth children j);

fun m children = size_list children;

fun orig index children =
  maps (fn j => map (nth index) (cvs children j)) (upt zero_nata (m children));

fun col children =
  maps (fn j => replicate (size_list (cvs children j)) j)
    (upt zero_nata (m children));

fun k index children = size_list (orig index children);

fun copies index children u =
  map_filter
    (fn x =>
      (if equal_nata (nth (orig index children) x) u
        then SOME (nth (col children) x, x) else NONE))
    (upt zero_nata (k index children));

fun memberb vs w = membera equal_nat vs w;

fun region_edges st to vs u =
  filter (fn e => memberb vs (nth to e)) (out_edges st (nth vs u));

fun target index children v c =
  let
    val hs = filter (fn (ca, _) => less_eq_nat ca c) (copies index children v);
  in
    (if null hs then NONE else SOME (snd (last hs)))
  end;

fun shift children j =
  sum_list monoid_add_int
    (map (fn ja =>
           plus_inta
             (times_inta (Int_of_integer (2 : IntInf.int))
               (int_of_nat (size_list (cvs children ja))))
             (Int_of_integer (2 : IntInf.int)))
      (upt zero_nata (suc j)));

fun cys children j = snd (nth children j);

fun off children =
  maps (fn j => map (plus_inta (shift children j)) (cys children j))
    (upt zero_nata (m children));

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

fun total_shift children =
  sum_list monoid_add_int
    (map (fn j =>
           plus_inta
             (times_inta (Int_of_integer (2 : IntInf.int))
               (int_of_nat (size_list (cvs children j))))
             (Int_of_integer (2 : IntInf.int)))
      (upt zero_nata (m children)));

fun n vs = size_list vs;

fun floor vs =
  times_inta (uminus_int (Int_of_integer (2 : IntInf.int))) (int_of_nat (n vs));

fun low vs children = minus_inta (floor vs) (total_shift children);

fun nbk vs children = nat (minus_inta one_inta (low vs children));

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

fun edges st to eid cst vs index =
  maps (fn u =>
         map (fn e => (u, (nth index (nth to e), nth cst (nth eid e))))
           (region_edges st to vs u))
    (upt zero_nata (n vs));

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
                      else (if equal_lista equal_int l2 l1 then Return l1
                             else rounds_from st to eid cst vs index children
                                    (minus_nat k one_nata) l2))
                  end)
         end);

fun merge st to eid cst vs index children bound =
  rounds_from st to eid cst vs index children
    (suc (min ord_nat bound (minus_nat (n vs) one_nata)))
    (replicate (n vs) zero_inta);

fun combine n st to eid cst =
  (fn vs => fn ks => fn bound =>
    (if null vs then Return []
      else merge st to eid cst vs (region vs (replicate n zero_nata))
             (filter (fn z => not (null (fst z))) ks) bound));

fun squeeze_labels zs =
  let
    val p = sort_key linorder_int (nth zs) (upt zero_nata (size_list zs));
    val q = squeeze (map (nth zs) p);
  in
    map (fn i => nth q (index equal_nat p i)) (upt zero_nata (size_list zs))
  end;

fun restrict_to z ws =
  (ws, squeeze_labels
         (map (fn v => nth (snd z) (index equal_nat (fst z) v)) ws));

fun sup_set A_ (Coset xs) a = Coset (filter (fn x => not (member A_ x a)) xs)
  | sup_set A_ (Set xs) a = fold (insert A_) xs a;

fun sup_seta A_ (Set xs) = fold (sup_set A_) xs bot_set;

fun band_union outs =
  sup_seta equal_nat
    (Set (map_filter (fn x => (if is_none (fst x) then SOME (snd x) else NONE))
           outs));

fun execute_band order join solve (Band_Node (p, ks, t, bi, outs, w, bo)) =
  let
    val rs = map (fn (k, e) => done_labels (solve k e)) ks;
  in
    (if membera (equal_option (equal_list equal_int)) rs NONE then NegCycle
      else let
             val kl = zip (map (order o fst) ks) (map the rs);
             val u = band_union outs;
           in
             (case join (order u)
                     (map (fn z =>
                            restrict_to z
                              (order (inf_set equal_nat (Set (fst z)) u)))
                       kl)
                     bi
               of Return ys =>
                 join (order p)
                   (map (fn (src, a) =>
                          restrict_to
                            (case src of NONE => (order u, ys)
                              | SOME aa => nth kl aa)
                            (order a))
                     outs)
                   bo
               | NegCycle => NegCycle)
           end)
  end;

fun dispatch_pass GMore neg done more = more ()
  | dispatch_pass (GDone xs) neg done more = done xs
  | dispatch_pass GNeg neg done more = neg ();

fun band_regions order trial shape join k =
  (if equal_nata k zero_nata then (fn _ => fn _ => NegCycle)
    else (fn x => fn incoming =>
           let
             val vs = order x;
             val d =
               min ord_nat incoming
                 (times_nata (nat_of_integer (4 : IntInf.int)) (size_list vs));
           in
             (if null vs then Return []
               else dispatch_pass (trial vs) (fn _ => NegCycle) Return
                      (fn _ =>
                        (if less_eq_nat (size_list vs)
                              (nat_of_integer (16 : IntInf.int)) orelse
                              less_nat d (nat_of_integer (2 : IntInf.int))
                          then NegCycle
                          else execute_band order join
                                 (band_regions order trial shape join
                                   (minus_nat k one_nata))
                                 (shape x d))))
           end));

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

fun trial_region n st to eid cst vs =
  gs_loop st to eid cst vs (region vs (replicate n zero_nata))
    (if less_eq_nat (size_list vs) (nat_of_integer (16 : IntInf.int))
      then size_list vs else nat_of_integer (2 : IntInf.int))
    (replicate (size_list vs) zero_inta);

fun band_correct n st to eid ef et =
  (fn c =>
    (if list_all (less_eq_int (uminus_int (Int_of_integer (2 : IntInf.int))))
          (costs ef et c)
      then map_option nth
             (done_labels
               (band_regions (sorted_list_of_set (equal_nat, linorder_nat))
                 (trial_region n (st true) (to true) (eid true) (costs ef et c))
                 (band_shape_at n st to eid ef et c)
                 (combine n (st true) (to true) (eid true) (costs ef et c))
                 (suc (plus_nata
                        (sum_list monoid_add_nat
                          (map (nth (masses n st)) (upt zero_nata n)))
                        (times_nata (nat_of_integer (4 : IntInf.int)) n)))
                 (Set (upt zero_nata n))
                 (times_nata (nat_of_integer (4 : IntInf.int)) n)))
      else NONE));

fun band_answer n st to eid ef et wa raw w t =
  solve_with_correction n st to wa raw w t
    (fn c =>
      (band_correct n st to eid ef et c,
        Call (Set (upt zero_nata n),
               times_nata (nat_of_integer (4 : IntInf.int)) n, [])));

fun take_bit_integer n k =
  modulo_integer k (power power_integer (2 : IntInf.int) n);

fun take_bit_int n (Int_of_integer k) = Int_of_integer (take_bit_integer n k);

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

fun row_certificate b h es =
  residue_scan b h es (fn v => equal_nata v zero_nata) (fn _ => zero_inta);

fun maxa A_ (Set (x :: xs)) =
  fold (max ((ord_preorder o preorder_order o order_linorder) A_)) xs x;

fun weight_bound a =
  maxa linorder_nat
    (insert equal_nat one_nata
      (Set (map (fn z => nat (uminus_int z)) (map (snd o snd) a))));

fun row_offsets n a out =
  offsets (edge_rows n (if out then map fst a else map (fst o snd) a));

fun row_heads n a out =
  map (nth (if out then map (fst o snd) a else map fst a)) (row_ids n a out);

fun solve_from_rows solver compact_edges vertex_count edge_cost =
  let
    val offsets = row_offsets vertex_count compact_edges;
    val heads = row_heads vertex_count compact_edges;
    val ids = row_ids vertex_count compact_edges;
    val raw = map (nth (map (snd o snd) compact_edges)) (ids true);
    val width = suc (bits vertex_count);
    val (_, a) =
      row_certificate width width
        (arcs vertex_count (offsets true) (heads true) raw);
  in
    solver vertex_count offsets heads ids (map fst compact_edges)
      (map (fst o snd) compact_edges)
      (weight_bound compact_edges)
      raw
      edge_cost
      a
  end;

fun band_core_answer x = solve_from_rows band_answer x;

fun band_public x = solve_reachable band_core_answer x;

end; (*struct Band_SSSP*)
