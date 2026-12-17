from array import array
from itertools import accumulate

# =============================================================================
# 1. جداول پایه چرخ 30 و چرخ 210 (محاسبه خودکار و دقیق هنگام بارگذاری)
# =============================================================================

_WHEEL_210_RES = tuple(
    r for r in range(210) if (r % 2) and (r % 3) and (r % 5) and (r % 7)
)  # دقیقاً 48 باقیمانده متباین با 210

def _build_phi_tab(modulus: int, small_primes: tuple[int, ...]) -> tuple[int, ...]:
    tab = [0] * modulus
    cnt = 0
    for r in range(1, modulus):
        if all(r % p != 0 for p in small_primes):
            cnt += 1
        tab[r] = cnt
    return tuple(tab)

_PHI3_TAB = _build_phi_tab(30, (2, 3, 5))       # شمارنده متباین با 30 (طول 30)
_PHI4_TAB = _build_phi_tab(210, (2, 3, 5, 7))   # شمارنده متباین با 210 (طول 210)


def phi4(x: int) -> int:
    """تعداد اعداد صحیح در بازه [1, x] که نسبت به 210 متباین هستند (زمان O(1))."""
    if x <= 0:
        return 0
    return 48 * (x // 210) + _PHI4_TAB[x % 210]


# =============================================================================
# 2. عملگرهای تمام‌صحیح (صفر ممیز شناور؛ مصون از خطا تا بی‌نهایت)
# =============================================================================

def isqrt(x: int) -> int:
    """ریشه دوم صحیح دقیق: floor(sqrt(x)) با روش نیوتن تمام‌صحیح."""
    if x < 2:
        return x
    r = 1 << ((x.bit_length() + 1) >> 1)
    while True:
        nr = (r + x // r) >> 1
        if nr >= r:
            return r
        r = nr


def icbrt(x: int) -> int:
    """ریشه سوم صحیح دقیق: floor(cbrt(x)) با روش نیوتن تمام‌صحیح."""
    if x < 2:
        return x
    r = 1 << ((x.bit_length() + 2) // 3)
    while True:
        nr = (2 * r + x // (r * r)) // 3
        if nr >= r:
            return r
        r = nr


def iroot4(x: int) -> int:
    """ریشه چهارم صحیح دقیق: floor(x^(1/4))."""
    return isqrt(isqrt(x))


def _log_scaled(x: int) -> int:
    """تقریب تمام‌صحیح 10000 * ln(x) بدون استفاده از لگاریتم اعشاری."""
    if x <= 1:
        return 0
    bx = x.bit_length() - 1
    p2 = 1 << bx
    return 6931 * bx + (20000 * (x - p2)) // (x + p2)


# =============================================================================
# 3. غربال بخش‌بندی‌شده چرخ 210 (wheel210_sieve_segment و توابع وابسته)
# =============================================================================

def wheel210_sieve_segment(low: int, high: int, base_primes: list[int]) -> list[int]:
    """
    یافتن تمام اعداد اول در بازه بسته [low, high] با غربال چرخ پیمانه 210.
    پیش‌شرط: base_primes شامل تمام اعداد اول تا دست‌کم isqrt(high) باشد.
    """
    if high < 2 or low > high:
        return []

    primes: list[int] = []

    # 1) چهار عدد اول سازنده چرخ 210
    for sp in (2, 3, 5, 7):
        if low <= sp <= high:
            primes.append(sp)

    start_val = 11 if low < 11 else low
    if start_val > high:
        return primes

    # 2) نگاشت بازه [start_val, high] به فضای شاخص چرخ 210 (k = phi4(m) - 1)
    k_start = phi4(start_val - 1)
    k_end = phi4(high) - 1
    size = k_end - k_start + 1
    if size <= 0:
        return primes

    is_prime = bytearray(b"\x01") * size
    limit_p = isqrt(high)
    res_tab = _WHEEL_210_RES
    phi4_tab = _PHI4_TAB

    # 3) خط‌زنی مضارب اعداد اول پایه p >= 11 روی چرخ 210
    for p in base_primes:
        if p < 11:
            continue
        if p > limit_p:
            break

        # کوچک‌ترین و بزرگ‌ترین عامل q متباین با 210 چنان‌که p*q در [start_val, high] باشد
        q_min = (start_val + p - 1) // p
        if q_min < p:
            q_min = p
        q_max = high // p
        if q_min > q_max:
            continue

        j_lo = phi4(q_min - 1)
        j_hi = phi4(q_max) - 1
        if j_lo > j_hi:
            continue

        if j_hi - j_lo < 48:
            # تعداد مضارب در این بلوک کم است: علامت‌گذاری مستقیم
            for j in range(j_lo, j_hi + 1):
                m = p * (210 * (j // 48) + res_tab[j % 48])
                idx = 48 * (m // 210) + phi4_tab[m % 210] - 1 - k_start
                is_prime[idx] = 0
        else:
            # تعداد مضارب زیاد است: برش آرایه‌ای در سطح C با گام دقیق 48 * p
            step = 48 * p
            for j in range(j_lo, j_lo + 48):
                m = p * (210 * (j // 48) + res_tab[j % 48])
                offset = 48 * (m // 210) + phi4_tab[m % 210] - 1 - k_start
                count = (size - 1 - offset) // step + 1
                is_prime[offset::step] = b"\x00" * count

    # 4) استخراج اعداد اول بازمانده بدون هیچ تقسیم یا باقی‌مانده
    q_block, r_idx = divmod(k_start, 48)
    base_val = q_block * 210
    for flag in is_prime:
        if flag:
            primes.append(base_val + res_tab[r_idx])
        r_idx += 1
        if r_idx == 48:
            r_idx = 0
            base_val += 210

    return primes


def wheel210_sieve_up_to(limit: int) -> list[int]:
    """تولید تمام اعداد اول <= limit با استفاده از چرخ 210."""
    if limit < 2:
        return []
    if limit <= 10:
        return [p for p in (2, 3, 5, 7) if p <= limit]
    small_primes = wheel210_sieve_up_to(isqrt(limit))
    return wheel210_sieve_segment(2, limit, small_primes)


def _build_pi_table(limit: int, base_primes: list[int]) -> array:
    """ساخت جدول O(1) تابع شمارنده pi(x) برای 0 <= x <= limit با سرعت C."""
    flags = bytearray(limit + 1)
    for p in base_primes:
        if p <= limit:
            flags[p] = 1
        else:
            break
    return array("I", accumulate(flags))


def wheel210_segmented_nth_prime(n: int) -> int:
    """یافتن n-امین عدد اول با غربال بلوکی چرخ 210 (بهینه برای n های کوچک و متوسط)."""
    small = (2, 3, 5, 7, 11)
    if n <= 5:
        return small[n - 1]

    # کران بالای قطعی روسر-شونفلد تمام‌صحیح
    bn = n.bit_length() - 1
    bbn1 = (bn + 1).bit_length() - 1
    upper = (694 * n * (bn + bbn1 + 2)) // 1000
    base_primes = wheel210_sieve_up_to(isqrt(upper))

    block_size = max(32_768, isqrt(upper))
    cnt = 0
    low = 2
    while True:
        high = min(upper, low + block_size - 1)
        for p in wheel210_sieve_segment(low, high, base_primes):
            cnt += 1
            if cnt == n:
                return p
        low = high + 1


# =============================================================================
# 4. شمارشگر دقیق زیرخطی ریشه چهارم لمر با پایه چرخ 210 (pi_lehmer_lmo)
# =============================================================================

def pi_lehmer_lmo(
    x: int,
    base_primes: list[int] | None = None,
    pi_small: array | None = None,
    pi_cache: dict[int, int] | None = None,
    phi_cache: dict[tuple[int, int], int] | None = None,
) -> int:
    """
    محاسبه دقیق تابع شمارنده اعداد اول pi(x) با فرمول ریشه چهارم لمر،
    پایه O(1) چرخ 210، برش مربعی برگ‌ها و بازگشت ایمن از سرریز پشته.
    """
    if x < 2:
        return 0

    # راه‌اندازی خودکار در صورت فراخوانی مستقل
    if base_primes is None or pi_small is None:
        pi_limit = max(16, isqrt(x), min(2_000_000, icbrt(x) ** 2))
        if base_primes is None:
            base_primes = wheel210_sieve_up_to(pi_limit)
        else:
            pi_limit = max(16, min(base_primes[-1], max(isqrt(x), min(2_000_000, icbrt(x) ** 2))))
        pi_small = _build_pi_table(pi_limit, base_primes)
    else:
        pi_limit = len(pi_small) - 1

    if x <= pi_limit:
        return pi_small[x]

    if pi_cache is None:
        pi_cache = {}
    if phi_cache is None:
        phi_cache = {}

    num_primes = len(base_primes)
    phi3_tab = _PHI3_TAB
    phi4_tab = _PHI4_TAB
    PHI_CACHE_MAX_X = 200_000

    def phi(xv: int, a: int) -> int:
        """شمارش اعداد [1, xv] غیربخش‌پذیر بر a عدد اول نخست (عمق <= log_11(x))."""
        if xv == 0:
            return 0
        if a <= 4:
            if a == 0:
                return xv
            if a == 1:
                return (xv + 1) >> 1
            if a == 2:
                return xv - (xv >> 1) - (xv // 3) + (xv // 6)
            if a == 3:
                return 8 * (xv // 30) + phi3_tab[xv % 30]
            return 48 * (xv // 210) + phi4_tab[xv % 210]

        pa = base_primes[a - 1]
        if xv < pa:
            return 1

        # برش مربعی دقیق: کوچک‌ترین مرکب متباین با p_1..p_a برابر (p_{a+1})^2 است
        if a < num_primes and xv <= pi_limit:
            p_next = base_primes[a]
            if xv < p_next * p_next:
                return 1 + pi_small[xv] - a

        use_cache = xv <= PHI_CACHE_MAX_X
        if use_cache:
            key = (xv, a)
            cached = phi_cache.get(key)
            if cached is not None:
                return cached

        # باز کردن بازگشت به حلقه برای حذف خطر سرریز پشته:
        # phi(xv, a) = phi(xv, 4) - sum_{k=5..a} phi(xv // p_k, k - 1)
        total = 48 * (xv // 210) + phi4_tab[xv % 210]
        for k in range(5, a + 1):
            pk = base_primes[k - 1]
            q = xv // pk
            # از آنجا که xv >= p_a >= p_k است، همواره q >= 1 است.
            # به محض آنکه q < p_{k-1} شود، تمام جملات باقی‌مانده دقیقاً برابر 1 هستند:
            if q < base_primes[k - 2]:
                total -= a - k + 1
                break
            total -= phi(q, k - 1)

        if use_cache:
            phi_cache[key] = total
        return total

    def _pi_rec(xv: int) -> int:
        if xv <= pi_limit:
            return pi_small[xv]
        cached = pi_cache.get(xv)
        if cached is not None:
            return cached

        a = pi_small[iroot4(xv)]
        b = pi_small[isqrt(xv)]
        c = pi_small[icbrt(xv)]

        # فرمول دقیق ریشه چهارم لمر
        ans = phi(xv, a) + ((b + a - 2) * (b - a + 1)) // 2

        # محاسبه مجموع‌های P2 و P3 (اندیس 1-مبنایی i متناظر با base_primes[i - 1])
        for i in range(a + 1, b + 1):
            w = xv // base_primes[i - 1]
            ans -= pi_small[w] if w <= pi_limit else _pi_rec(w)
            if i <= c:
                bi = pi_small[isqrt(w)]
                for j in range(i, bi + 1):
                    # همواره w // p_j = xv // (p_i * p_j) < sqrt(xv) <= pi_limit
                    ans -= pi_small[w // base_primes[j - 1]] - j + 1

        pi_cache[xv] = ans
        return ans

    return _pi_rec(x)


# =============================================================================
# 5. فرمول ترکیبی فوق‌سریع و بدون خطا: H_Fast(n) (T(517))
# =============================================================================

def H_Fast(n: int) -> int:
    """
    محاسبه دقیق n-امین عدد اول (p_n) برای هر n >= 1 تا بی‌نهایت،
    بدون ممیز شناور و با تضمین بی‌قیدوشرط صحت و سرعت زیرخطی.
    """
    if n < 1:
        raise ValueError("ورودی n باید عدد صحیح مثبت (n >= 1) باشد.")

    # 1) مقادیر بدیهی
    small = (2, 3, 5, 7, 11)
    if n <= 5:
        return small[n - 1]

    # 2) مسیر مستقیم و فوق‌سریع برای n های کوچک و متوسط
    if n <= 10_000:
        return wheel210_segmented_nth_prime(n)

    # 3) بازه قطعی و بی‌قیدوشرط روسر-شونفلد تمام‌صحیح [L, U]
    bn = n.bit_length() - 1
    bbn = bn.bit_length() - 1
    bbn1 = (bn + 1).bit_length() - 1
    L = (693 * n * (bn + bbn - 2)) // 1000 + 1
    U = (694 * n * (bn + bbn1 + 2)) // 1000

    # 4) برآورد تیز تمام‌صحیح (مبتنی بر دو جمله نخست بسط چیپولا) محصور در [L, U]
    ln_n = _log_scaled(n)
    ln_ln_n = _log_scaled(ln_n) - 92103  # 10000 * ln(ln(n))
    cipolla_corr = ((ln_ln_n - 20000) * 10000) // ln_n
    x0 = (n * (ln_n + ln_ln_n - 10000 + cipolla_corr)) // 10000
    if x0 < L:
        x0 = L
    elif x0 > U:
        x0 = U

    # 5) پیش‌محاسبه مشترک اعداد اول پایه و جدول pi_small (یک‌بار برای کل اجرا)
    pi_limit = max(isqrt(U), min(2_000_000, icbrt(U) ** 2))
    base_primes = wheel210_sieve_up_to(pi_limit)
    pi_small = _build_pi_table(pi_limit, base_primes)
    pi_cache: dict[int, int] = {}
    phi_cache: dict[tuple[int, int], int] = {}

    # 6) یک‌بار شمارش دقیق + حلقه ایمن‌سازی تطبیقی (مستقل از فرضیه ریمان)
    c0 = pi_lehmer_lmo(x0, base_primes, pi_small, pi_cache, phi_cache)
    delta_cap = max(16_384, (icbrt(n) ** 2) // max(1, bn * bn))

    secant_tries = 0
    while abs(n - c0) * x0.bit_length() > delta_cap:
        if c0 < n:
            L = x0 + 1
        else:
            U = x0
        if U - L <= delta_cap:
            break

        # حداکثر 2 گام وتری برای همگرایی فوق‌سریع؛ سپس دودویی قطعی O(log n)
        if secant_tries < 2:
            step = ((n - c0) * _log_scaled(x0)) // 10000
            cand = x0 + step
            secant_tries += 1
            if L < cand < U:
                x0 = cand
            else:
                x0 = (L + U) >> 1
        else:
            x0 = (L + U) >> 1

        c0 = pi_lehmer_lmo(x0, base_primes, pi_small, pi_cache, phi_cache)

    # 7) غربال بیتی محلی چرخ 210 با خروج فوری (break/return)
    block_size = max(32_768, isqrt(U))

    if c0 < n:
        # پیمایش رو به جلو از x0 + 1
        cnt = c0
        low = x0 + 1
        while True:
            high = min(U, low + block_size - 1)
            for p in wheel210_sieve_segment(low, high, base_primes):
                cnt += 1
                if cnt == n:
                    return p
            low = high + 1
    else:
        # پیمایش رو به عقب از x0 (پوشش هم‌زمان حالت‌های c0 == n و c0 > n)
        cnt = c0
        high = x0
        while True:
            low = max(L, high - block_size + 1)
            seg_primes = wheel210_sieve_segment(low, high, base_primes)
            for p in reversed(seg_primes):
                if cnt == n:
                    return p
                cnt -= 1
            high = low - 1


# =============================================================================
# 6. آزمون راستی‌آزمایی و زمان‌سنجی
# =============================================================================

if __name__ == "__main__":
    import time

    test_cases = [
        (1, 2),
        (5, 11),
        (10, 29),
        (25, 97),
        (100, 541),
        (1_000, 7_919),
        (10_000, 104_729),
        (10_001, 104_743),       # آزمون دقیق مرز ورود به مسیر Lehmer/LMO
        (100_000, 1_299_709),
        (1_000_000, 15_485_863),
        (10_000_000, 179_424_673),
    ]

    for n_val, expected in test_cases:
        t0 = time.perf_counter()
        result = H_Fast(n_val)
        dt_ms = (time.perf_counter() - t0) * 1000
        assert result == expected, f"خطا در n={n_val}: خروجی {result} != انتظار {expected}"
        print(f"H_Fast({n_val:>10,}) = {result:>12,}   [{dt_ms:8.2f} ms]  OK")