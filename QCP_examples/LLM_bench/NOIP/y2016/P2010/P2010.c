/*@ Extern
      (FourDigitReverse : Z -> Z -> Prop)
      (MonthDays : Z -> Z -> Z)
      (MonthDayValid : Z -> Z -> Z -> Prop)
      (GregorianDate : Z -> Prop)
      (PalindromicDateCount : Z -> Z -> Z -> Z)
      (Spec : Z -> Z -> Z -> Prop)
*/
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2010.paldates_lib */

int reverse_year(int year)
/*@ Require 1000 <= year && year <= 9999
    Ensure 0 <= __return && __return <= 9999 &&
           FourDigitReverse(year, __return)
*/
{
    return (year % 10) * 1000 + (year / 10 % 10) * 100
         + (year / 100 % 10) * 10 + year / 1000;
}

int days_in_month(int year, int month)
/*@ Require 1000 <= year && year <= 9999 &&
            1 <= month && month <= 12
    Ensure __return == MonthDays(year, month) &&
           28 <= __return && __return <= 31
*/
{
    if (month == 2) {
        if (year % 400 == 0) {
            return 29;
        }
        if (year % 4 == 0 && year % 100 != 0) {
            return 29;
        }
        return 28;
    }
    if (month == 4 || month == 6 || month == 9 || month == 11) {
        return 30;
    }
    return 31;
}

int valid_month_day(int year, int month, int day)
/*@ Require 1000 <= year && year <= 9999 &&
            0 <= month && month <= 99 && 0 <= day && day <= 99
    Ensure 0 <= __return && __return <= 1 &&
           (__return == 1 <=> MonthDayValid(year, month, day))
*/
{
    if (month < 1 || month > 12 || day < 1) {
        return 0;
    }
    int limit = days_in_month(year, month);
    if (day > limit) {
        return 0;
    }
    return 1;
}

int count_palindromic_dates(int first, int last)
/*@ Require 10000101 <= first && first <= last && last <= 99991231 &&
            GregorianDate(first) && GregorianDate(last)
    Ensure Spec(first, last, __return)
*/
{
    int year = 1000;
    int count = 0;
    /*@ Inv Assert first == first@pre && last == last@pre &&
          10000101 <= first && first <= last && last <= 99991231 &&
          1000 <= year && year <= 10000 &&
          0 <= count && count <= year - 1000 &&
          count == PalindromicDateCount(first, last, year)
    */
    while (year <= 9999) {
        int reversed = reverse_year(year);
        int date = year * 10000 + reversed;
        if (first <= date && date <= last) {
            int month = reversed / 100;
            int day = reversed % 100;
            int valid = valid_month_day(year, month, day);
            if (valid == 1) {
                count = count + 1;
            }
        }
        year = year + 1;
    }
    return count;
}
